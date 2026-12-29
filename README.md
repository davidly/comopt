# comopt

Convert a CP/M-80 COM image into Z80 source for Microsoft M80, then run a
peephole pass on that listing. The generic pass works from Z80 instruction
patterns. Turbo Pascal 1.00, 2.00A and 3.01A have a separate runtime pass.

## Build and run

On Linux, use a C++17 compiler and put ntvcm on PATH. The C++ program itself
has no emulator dependency. The full build uses M80.COM and L80.COM in
`~/github/cpm_compilers/m80`. Set M80_DIR to override that directory.

```sh
cd ~/github/comopt
./m.sh
./optimize.sh path/to/PROGRAM.COM out-program
./optimize.sh -O2 path/to/PROGRAM.COM out-speed
ntvcm -c -p out-speed/FAST.COM
```

Choose a new output directory. The script invokes the assembler and linker in
a scratch directory. It compares BASE.COM with the input byte for byte before
optimizing. It discards only the extra disk record padding L80 appends to
partial records. The script leaves the original untouched and does not run
the input or output. The two MAC files contain the original and optimized
source. FAST.COM is the linked result. The default preserves file size and
recognized Pascal runtime bytes. The -O2 mode keeps generic images the
same size and can expand recognized Pascal images. The -O3 mode adds a
pass that moves code inside generic images. See
[Whole-routine optimization](#whole-routine-optimization--o3).

On Windows, build with Visual C++ from an x64 developer command prompt
and use the batch file. It finds ntvcm.exe on PATH or in `c:\ntbin`; set
NTVCM to use another copy. Python 3 must be installed.

```bat
cd \github\comopt
m.bat
optimize.bat -O2 path\to\PROGRAM.COM out-speed
ntvcm -c -p out-speed\FAST.COM
```

Both scripts run `optimize.py`, which holds the shared logic. It looks for
M80 in the sibling `cpm_compilers\m80` folder; set CPM_COMPILERS to the
cpm_compilers checkout, or M80_DIR to the folder itself.

For listings alone, run the two stages directly.

```sh
./comopt PROGRAM.COM BASE.MAC
./comopt -O BASE.MAC FAST.MAC
./comopt -O2 BASE.MAC SPEED.MAC
./comopt -O3 BASE.MAC FASTEST.MAC
./comopt -O3 -g:profile.csv BASE.MAC FASTEST.MAC
```

The optimizer reads comopt's own annotated source format. Keep the comments
and labels intact. This is not a general parser for handwritten macros.

## How it works

The decoder begins at 0100h, follows direct calls and branches, and marks
targets with labels. It uses DB for data, unreachable bytes, truncated or
unsupported instructions, and encodings that M80 would otherwise change.
For Pascal, the startup sequence supplies the application limit. String
output calls take a length-prefixed literal at the return address. The
decoder recognizes these addresses in the local distributions.

| Compiler | Entry | Initialization | Write literal |
|---|---|---|---|
| 1.00 | 1D76h | 0485h | 1940h |
| 2.00A | 1FC9h | 04B2h | 1981h |
| 3.01A | 20E3h | 04D5h | 17BBh |

Other images can use generic Z80 decoding. A matching Pascal signature
with malformed startup instructions or a bad code limit is rejected.

## Default optimization

A typical Turbo Pascal expression saves HL, computes a value in HL, then
pops the old value into DE. When the intervening instructions leave DE
alone and do not access the stack, two register moves replace PUSH and POP,
saving 13 Z80 T-states. The same rule works for BC. A second rule loads DE
directly when HL is saved, loaded, exchanged, and restored. It fills any
unused bytes with NOPs. Labels and data end a matching window. The comment
above each replacement gives its original address and instructions.

These passes target speed. Image length and the addresses outside each
replacement stay fixed. They assume ordinary compiler stack usage, including
that popped stack storage is dead and the calculation does not alias it.
Static tracing can miss indirect entries or mistake embedded data for code.
Self-modifying programs, other runtime versions, timing-sensitive code and
code observing the refresh register need individual review. A successful
round trip checks the original listing. Test optimized programs separately.

## Basic-block optimization (-O2)

After the other passes, `block.hxx` scans the remaining annotated instructions
in generic COMs and Pascal application code. It tracks constants forward in
A, B, C, D, E, H and L, including the overlapping 16-bit pairs. A backward
scan checks which values are still needed. Partial flag updates conservatively
read F. A label, control transfer, unknown instruction or earlier rewrite
ends the analysis with every register live.

The pass folds constant arithmetic, drops redundant loads and removes dead
register writes. For example, loading FFFFh into HL and incrementing HL
before RET becomes a load of zero, RET and one unreachable NOP. Memory
accesses and stack operations keep their original addresses. The pass
requires a net cycle saving after accounting for reachable padding.
Search FAST.MAC for `; block` to find the rewritten ranges.

## Whole-routine optimization (-O3)

-O3 runs every -O2 pass, then `flow.hxx` works on whole routines. The file
size stays the same. Recognized Turbo Pascal images get the -O2 result.

The other passes rewrite a sequence inside its own bytes. This one cuts the
program into ranges that start at fixed addresses: CALL targets, constants
and data words that could be pointers, branch targets from other ranges and
code after data. Entry points keep their addresses, but code between them can
move. Bytes saved in one place pay for changes elsewhere in the range, and
padding goes behind an unconditional jump where it never runs. The pass can

* track registers, constants and stored bytes through a block, and replace
  up to 14 instructions with a cheaper sequence for the same values
* drop loads, stores to registers and flag updates that nothing reads,
  including across calls to routines whose effects are known
* copy small leaf routines into their callers
* order blocks so the common path falls through, use JR, DJNZ and direct
  returns, and turn a CALL before RET into a jump.

Search FAST.MAC for `; ... flow` to find the rebuilt ranges.

Moving code is only safe if all of it is known, so the pass changes only
instructions it can reach from 0100h by branches and calls that return to a
known place. A CALL that may read the bytes after it stays next to them. Everything else stays untouched, and its bytes are searched for
possible addresses. A program that hides code behind its calls is left alone.
Each rewritten block also runs on 48 random machine states next to the
original, using the model in `z80op.hxx`. Any difference in live registers,
flags or memory rejects it.

These checks do not cover everything. -O3 can break a program that jumps
to a computed address inside a routine, patches or checksums its own code,
depends on exact timing, or reads the stack below SP. PROPAS.COM of Pro
Pascal 2.1 checks itself and stops with "Bad copy of program" after any
change. The result needs a Z80: do not run it with `ntvcm -8`. Use -O2 if
in doubt.
Without a profile, branch frequencies are estimates, so a few loops can get
slightly slower.

On 356 benchmark programs from cpm_compilers (Turbo Pascal excluded), all
printed the same results as the originals:

| Cycles saved over the original | Mean | Median |
|---|---:|---:|
| -O2 | 7.56% | 2.04% |
| -O3 | 9.74% | 4.11% |
| -O3 with a profile | 10.06% | 4.65% |

Compared with -O2, 233 programs were faster, by up to 21.8%, and one was
slower, by 0.01%. With a profile 242 were faster and none slower. Programs
that spend their time in an interpreter, or in code the pass cannot reach with
certainty, gain little.

So do programs from a compiler that already optimizes well. On 886 test
programs built with dcc, -O3 saved 0.89% on average (median 0.31%). 705 were
faster, by up to 17.3%, and 103 slower, by at most 0.19%.

### Using a real profile

`ntvcm -g:<file>` counts how often each instruction runs and each conditional
branch is taken. Given that file, -O3 uses the counts in place of its
estimates to order blocks and to choose what to copy into callers. Profile the
-O2 build, because -O3 starts from the same code at the same addresses:

```sh
./optimize.sh -O2 PROGRAM.COM out-speed
ntvcm -g:profile.csv out-speed/FAST.COM
./optimize.sh -O3 -g:profile.csv PROGRAM.COM out-fastest
```

Use input that is typical for the program. In FAST.MAC, rebuilt lines show
their counts, as in `;ran 256 took 31`. A profile only affects which rewrites
are chosen, so a wrong one can cost speed but not correctness. comopt warns
if more than 2% of it does not match the code, as when it was taken from the
original program, or when the program overwrites itself or loads an overlay.
It needs an ntvcm that writes the `runs` and `taken` columns.

Compared with -O3 alone, a profile made 211 of the 356 programs faster, by up
to 7.6%, and 11 slower, by at most 0.13%. The programs were measured on the
same input they were profiled with.

### Checking the tools

`toolaudit.py -O3` optimized the compilers and linkers themselves: 490 of 495
cases pass, 44 of them with a runtime copied from an optimized tool. The other
five are PROPAS.COM.

Run `ctest.py`, `slowtest.py`, `tooltest.py` and `toolaudit.py` with `-O3` to
repeat those suites at this level. Checks that call one routine by its address
run at -O2 only.

## Benchmarking all compilers

Build comopt and run the benchmark driver from the sibling cpm_compilers
checkout.

```sh
./m.sh
cd ../cpm_compilers
python3 perfrun.py --comopt -j 8
```

On Windows, run `m.bat`, then `perfrun.bat --comopt -j 8` in cpm_compilers.
Use `-b ttt` for one benchmark or `-k` to retain logs. The driver runs
optimize.py -O2 on generated standalone COMs in temporary directories.
It records the optimized TTT size and checks the usual expected results.
Other rows still run and are marked unoptimized in the notes. A failed
optimization is a failed benchmark. The output goes to perfrun_comopt.csv,
leaving perfrun_results.csv intact. Set COMOPT_DIR for a different checkout.

## Generic optimization (-O2)

For an ordinary COM, comopt uses the instructions and branch targets in
the listing. There is no compiler selection flag or table of C runtime
addresses. Each replacement occupies its original byte range. This avoids
assuming that the program has spare memory after its last byte.

* Redirect chains of direct jumps, replace jumps to returns and inline
  small leaf routines that use only registers.
* Simplify word updates, comparisons and redundant conditional returns.
* Recognize restoring division and shift-and-add multiplication loops.
  The replacement multiplier stops when all remaining multiplier bits
  are zero. Large multipliers can take longer.
* Fold Small-C and Q/C division helper calls into a 39-byte trial loop.
  The 37-byte MESCC variant uses a shorter test. Both skip the first
  eight trials when the high dividend byte is known to be smaller than
  the divisor magnitude. The original signed wrappers remain in place.
* Shift register pairs directly in the Small-C multiplication loop.
  For the Whitesmith stack-based routine, keep both operands and the
  product in registers until the final writeback.
* In BDS C, normalize small divisors a byte at a time, replace calls
  to the unsigned comparison helper with trial subtraction, and use
  paired Z80 shifts in multiplication. The comparison target is matched
  by its instructions because its location differs between versions.
* Keep Whitesmith division operands in registers and reconstruct the
  caller's stack results. This requires matching the known direct callers
  that discard scratch registers.
* SuperSoft C and Digital Research Pascal/MT add a negated divisor.
  Test the high dividend byte before entering the loop to skip eight
  iterations when possible. Pascal/MT also accepts a wider dividend,
  so its loop handles a shifted-out bit explicitly.
* Combine byte shifts in pairs when the accumulator and changed flags
  are overwritten before use. Skip repeated indexed loads on a taken
  branch when a matched comparison preserves their values.

The output targets a Z80. Even when the input uses only 8080 instructions,
-O2 can introduce Z80 instructions. As with any static pass, an indirect
entry into a rewritten sequence, a patchable jump vector, a memory-mapped
device or inline data that resembles instructions can invalidate a match.
Use the original program as a reference and test the inputs you care about.

### Floating point, dispatch and procedure calls

* Manx floating multiplication shifts a 128-bit buffer. When the next
  multiplier byte is zero, one overlapping LDDR copy replaces eight
  full shifts. Nonzero bytes still use individual bits. Savings depend
  on the multiplier. Dense values can incur extra byte-test overhead.
* Whitesmith floating multiplication uses RR and RL directly on memory
  with three-byte and two-byte loop bodies. Whitesmith Pascal's subscript
  check builds its frame inline and uses adjacent stack arguments. Its
  original error code and both error paths remain in place.
* Pascal/MT dispatches through a table of 256 addresses. The decoder checks
  the dispatcher and three groups of 64 repeated table entries before
  following the corresponding handlers. Each handler can reuse the zero
  high byte of BC and return directly to the saved instruction pointer.
  The table and bytecode remain untouched.

The C tests check 256 full-width Manx products per release against Python
integers. The slow compiler tests compare the raw bytes of 225 Whitesmith
double products and probe valid and invalid Pascal array indices. They
also check that Pascal/MT's dispatch table remains byte-identical.

### Manx Aztec C 1.06D

These measurements compare ntvcm Z80 cycles before and after -O2.
Timing code in TTT can change the exact count slightly.

| Benchmark | Original cycles | Optimized cycles | Saved |
|---|---:|---:|---:|
| MMI | 42,015,757 | 20,349,132 | 51.6% |
| E | 118,679,059 | 84,705,150 | 28.6% |
| MM | 437,347,613 | 132,314,031 | 69.7% |
| TM | 1,126,507,997 | 1,073,790,276 | 4.7% |
| SIEVE | 128,594,334 | 124,622,320 | 3.1% |
| TTT | 21,567,378 | 21,157,608 | 1.9% |

HI-TECH C 3.09 SIEVE used 9.2% fewer cycles. Several other HI-TECH,
BDS C and Eco-C benchmarks changed by less than 1%. A valid listing
may contain no useful optimization opportunities.

## Turbo Pascal optimization (-O2)

For recognized Pascal images, -O2 adds the default
peepholes and matches the original instructions before redirecting
specific runtime loops or application calls to appended Z80 routines.

* Integer multiplication shifts the multiplier in A and unrolls both bytes.
  Multiplication by a constant becomes shifts and adds of HL.
* DIV and MOD share an eight-bit path when the divisor and quotient fit
  in one byte. Larger magnitudes use four division steps per iteration.
  A byte divisor below 80h needs no ninth remainder bit, so its loop is
  shorter. Nonnegative operands skip the two absolute-value calls. Turbo
  still handles negative operands and division by zero.
* Real multiplication unrolls eight mantissa shifts at a time.
* Signed relational operators inline the comparison in the Boolean wrapper.
  An IF or WHILE on an integer comparison branches on the flags instead,
  without forming the Boolean. A comparison with a constant runs in the
  original bytes, with both sign bits flipped so that an unsigned
  subtraction gives the signed result. Equality with zero tests H OR L.
* A CASE statement with five or more labels spanning fewer than 64 values
  jumps through a table instead of testing each label in turn. Other
  selectors rejoin the original chain with its registers and flags.
* IF Odd(x) rotates the low bit into the carry instead of calling the
  runtime. Adding or subtracting 1 or 2 becomes INC HL or DEC HL.
* Constant word subscripts fold into direct loads before equality tests.
  Indexed zero tests use subtraction with borrow to form the Boolean, or
  branch on the element itself in an IF or WHILE.
* Increment-and-compare loops use an 8-bit comparison when the incremented
  counter is nonnegative and at most a bound below 0FFh. The full signed
  comparison handles all other cases. When the loop head reloads the
  counter, the loop jumps past that load.
* An array base pushed around index arithmetic that uses DE is kept in BC.
* Fixed-size recursive frame copies of 8 to 64 bytes use an unrolled sequence
  of LDI instructions, retaining the runtime's heap check and error path.

The branch, CASE, Odd, increment, loop, constant multiplication and array
base rewrites leave different values in registers than the original: no
Boolean in HL, or changed BC, DE, A or flags. They apply only where a liveness scan of the
original listing shows that every path overwrites those registers before
reading them. The scan follows jumps, and calls into the runtime with a
return stack. It tracks register values saved on the stack, and the
return address that a procedure pops to reach its arguments. Multiply,
DIV, MOD and the comparison helpers have fixed summaries. A procedure's
RET continues after every CALL of that procedure, since Turbo enters
procedures only by CALL. EXX swaps the tracked registers with the other
bank, as on the exit through the runtime's frame restore. Any
instruction it does not model counts as a read.

In Turbo images, a 16-bit constant that points inside a decoded
instruction no longer becomes a label. Such a label split the instruction
into data and blocked rewrites around it.

The original code addresses stay fixed. The startup heap pointer moves
past the new code. The pass checks the static stack boundary with a 1 KiB
margin. Programs using dynamic allocation, recursion, custom memory layouts
or overlays may still run out of room. The heap cost also includes the
original image's final record padding. Use the default for tight programs.

Measured reductions in ntvcm Z80 cycles against the original COM images
span all three compiler versions. The size column shows file growth.

| Program | Cycles saved | Extra bytes |
|---|---:|---:|
| SIEVE | 30.0% | 23 |
| TTT | 38.9–39.3% | 530–546 |
| E | 65.0–66.8% | 369–416 |
| MMI | 24.2–24.3% | 381–451 |
| MM | 20.7% | 245 |
| FLOAT | 12.6–12.9% | 245 |

## Regression tests

```sh
python3 -B ctest.py
python3 test.py
```

On Windows, run the same scripts with `py -3` from a developer command
prompt, since each one rebuilds comopt.exe with m.bat. toolaudit.py
builds an instrumented ntvcm with g++ and runs only on Linux or WSL.

The C suite builds the benchmarks in temporary copies of Manx Aztec C
1.05, 1.06B and 1.06D, BDS C 1.60, HI-TECH C 3.09 and Eco-C 3.43. It
compares linked bytes before optimization, file sizes and program output,
ignoring elapsed times. A separate 1.06D test checks 324 signed input pairs.

The Pascal suite uses TURBOCL.COM in temporary directories. Set TP1_DIR,
TP2_DIR or TP3_DIR to override the corresponding compiler directory
under ~/github/cpm_compilers. It checks both modes on the six benchmarks
and on 400 signed operand pairs for each compiler. BOUND checks negative
counters, the 255/256 boundary and array comparisons. RELOPS branches on
every relation between those operands and against constants at the
signed limits. MULK multiplies them by constants on either side,
including zero, negative factors, 7FFFh and 8000h. CASES probes CASE
statements with gaps, negative and distant labels, label lists, ranges
and no ELSE. LOOPS covers counted loops that reload their counter. The suite compares the
original listing's linked bytes, runtime bytes in default mode, output
(excluding TTT's elapsed time), and emulated Z80 cycles. Fixtures also
cover branch targets, overlapping instructions, data, indexing, stack
transfers, malformed images and insufficient space.

## Optimizing the build tools

Run `python3 -B tooltest.py` to measure the tools themselves. Run each
test script separately because each rebuilds comopt. The test optimizes
temporary copies with `-O2`, builds the same sources with both toolchains,
and compares console output and nonempty files byte for byte. It checks
ASM, LST, O, SYM and COM for Manx, CRL, SYM and COM for BDS, and the
final COM for HI-TECH. The HI-TECH driver can return success after a
compiler error, so the test removes stale outputs before each build.

The Microsoft 3.44 tests assemble and link 15 MAC files from the
`cpm_compilers/m80` directory, plus the generated BASE listings for M80
and L80. Both toolchains must produce identical REL, PRN and COM files.
The two self-builds must also reproduce the original tool binaries.
Use a complete checkout for this suite. An M80_DIR containing just the
two executables is sufficient for optimization but lacks the test sources.

M80 passes its main entry in HL to a startup stub. The decoder follows
that entry when the stub saves HL and the stack setup reloads and pushes
the same word. Two generic `-O2` rules speed up buffer initialization.
A counted byte fill uses DJNZ and recreates the final DEC B flags.
A range clear counts down the low byte first, then clears 256 bytes at
a time. It requires a matching subtraction helper and preserves the
empty-range case. Both rewrites keep the original code size.

| Tool | Original cycles | Optimized cycles | Saved |
| --- | ---: | ---: | ---: |
| M80 | 2,153,200,365 | 2,147,661,034 | 0.257% |
| L80 | 149,610,509 | 141,133,919 | 5.666% |
| Combined | 2,302,810,874 | 2,288,794,953 | 0.609% |

The totals include assembly listings and both self-builds. L80 saves
roughly half a million cycles per link, so smaller inputs see a larger
percentage improvement.

On SIEVE, E, TTT, MMI, MM and TM, Manx 1.06D saved 1.565% of total
emulated Z80 cycles with CC and 1.575% with CZ. AS alone saved 2.376%
and 2.409% of its own cycles respectively. HI-TECH 3.09 saved 1.005%.
BDS 1.60 saved 6,164 cycles across five builds (MM omitted).

Keep the original tools. This sample cannot establish equivalence on
arbitrary inputs. Inline parameters can look like code. For example,
HI-TECH P1.COM passes a frame size after a call. The disassembler now
recognizes the specific helper and skips its two-byte parameter.
Other calling conventions and embedded runtimes still require review.

## Benchmarks selected from images/table.xlsx

Run `python3 -B slowtest.py` to build and compare 62 applications from
17 compilers. It uses temporary copies and corrects FORTRAN comment
markers in the SuperSoft sample. It also checks the S-BASIC multiply
routine against 144 products, including zero and high-bit operands.
The suite also calls the original and optimized arithmetic helpers
directly with 361 operand pairs, or 342 for routines requiring a nonzero
divisor. It compares returned registers and flags. The Whitesmith tests
exercise the separate quotient and remainder wrappers. Pascal/MT tests
cover both the ordinary dividend and an entry with a nonzero high word.

The table shows the percentage of emulated Z80 cycles saved by `-O2`
relative to the original COM. All optimized images retained their size.

| Compiler | SIEVE | E | MMI | TTT |
|---|---:|---:|---:|---:|
| G. Ohnysty S-BASIC 5.4b | 15.06% | 15.54% | 31.41% | 6.50% |
| SuperSoft Ada 1.20a | 9.09% | 3.41% | 6.28% | 8.66% |
| Small-C 1.2 | 7.53% | 48.15% | 12.37% | 4.00% |
| Small-C 2.7 | 13.59% | 52.11% | 16.29% | 0.56% |
| Q/C 1.0 | 13.66% | 50.86% | 13.02% | 5.37% |

The optimizer matches instructions rather than compiler names. It can
terminate multiplication when the remaining multiplier becomes zero,
move a linked-list loop test to the bottom, and inline a word fetch
when a neighboring instruction frees enough space. Multiplication gains
depend on the operands. Full-width multipliers can cost more cycles.
The optimized multiply uses Z80 shifts even on an 8080 input.

SIEVE saved at most 0.17% on Nevada FORTRAN 3, Oxford Pascal 2.1,
Clive Partridge BCPL, SuperSoft FORTRAN 3.2 and MESCC 1.24.

## Auditing the tools used by perfrun

Run `python3 -B toolaudit.py -j 6` on Linux with sibling checkouts of
`ntvcm` and `cpm_compilers` and the normal perfrun prerequisites. Use
`--keep` to retain the scratch directory for debugging. The script builds
a private instrumented ntvcm, traces launches and COM reads, runs
`optimize.sh -O2` once per distinct input, and repeats the same benchmarks
with accepted replacements in temporary copies. A rejected image stays
original. Source toolchains are left alone.

`out/tool-audit/tools.csv` records emulated cycles for completed launches.
A driver includes any stages it loads in the same emulator. Read-only
entries may be overlays or runtime data and have no separate timing.
Unfinished invocations (including the first System/z BZ pass) are
counted separately. Generated benchmark execution is excluded.

`out/tool-audit/cases.csv` compares perfrun validation, program output
apart from timing, trace order and hashes of benchmark-named artifacts.
The runtime status means every changed byte matches an edit in a tool, either at the same offset or within a matching
relocated span. Review these separately, since a copied runtime changes
the generated executable. Other differences or failures give a nonzero
exit status. A passing run covers the tested inputs only. Inline operands,
overlays and self-modification can still defeat static decoding.

The 105-row audit found 224 distinct tool images. Before the decoder
fixes, 75 of 495 cases failed. Afterward all passed, with 15 runtime
differences across BLS Pascal, Nevada FORTRAN and SuperSoft FORTRAN.
Three Turbo Pascal compiler images failed the startup check and were
left unchanged. The largest measured cycle reductions were 18.91% for
SuperSoft C 1.1.25 C2.COM and 17.59% for its CC.COM.

## Second pass over unchanged applications

Of the 124 applications still tied at perfrun's millisecond resolution,
19 improved across seven toolchains. The largest reductions were 9.35%
for HI-TECH C 3.09 E and 6.59% for Oxford Pascal E. The full comparison
now has 266 faster applications and 105 ties. The local report in
`out/unchanged-pass2.csv` includes original, previous and new cycle counts.
Cycle counts cover the full execution, while TTT times are per iteration.

The new rules keep a quotient in registers, shorten Booth multiplication
loops, and reuse a stored word when a matching reload can be bypassed.
The Pascal interpreter's adjacent integer helpers are identified by their
code and branch destinations. Programs that load an interpreter or overlay
at runtime can spend most of their cycles outside the COM image.

Run `python3 slowtest.py` to check the arithmetic against linked FTL,
HI-TECH and Oxford routines. The probes compare register dumps, with
bounded inputs for Pascal routines that trap arithmetic overflow.
`python3 test.py` also exercises the loop and reload rules, including a
second entry that bypasses the store.

## Third pass over unchanged applications

Twenty of the remaining 105 ties improved across ten compiler versions.
The full comparison now has 286 faster runs, 85 unchanged and no slower
runs at perfrun resolution. The local file `out/unchanged-pass3.csv`
records the 105 comparisons, including cycle counts before and after.

The largest reductions were 29.65% for SuperSoft Ada 2.10 E and 16.96%
for Q/C 3.1a E. The Ada loop keeps the divisor and iteration count in
registers. Q/C skips eight empty trials for a byte-sized dividend while
retaining the original zero-remainder test. Other rules shorten packed
decimal shifts, replace counted copies with LDIR and reuse a tested
array address. These rules target Z80 execution.

All changed applications ran with matching normalized output. In the
compiler audit the Nevada FORTRAN loader now passes 32 changed runtime
bytes into each generated program. The output comparison still flags
these files for review.

## Fourth pass over unchanged applications

Fifteen of the 85 previous ties improved at millisecond resolution.
Seven more used fewer cycles without changing the displayed time. The
full comparison now has 301 faster runs and 70 ties. See the local
`out/unchanged-pass4.csv` for paired times and cycle counts.

The Van Valzah Pascal routines now count repeated additions in groups
of 256, reducing integer matrix time by 22.12%. The BCPL and FORTRAN
shifts keep relative branches so the loops can be copied to a new
address. The Pro Pascal multiplier is discovered indirectly only in
application images with a zero-filled startup area. The compiler stages
check their own images and must remain unchanged.

The compiler audit found 24 output files with embedded runtime edits
across five toolchains. Arnor BCPL contains multiple copies of its loop.
The audit reports a matching span, which may not be unique. The slow
tests also relocate the optimized loop before checking its registers.

## Fifth pass over unchanged applications

Profiles of the 70 remaining ties showed where their cycles went. In 41
of them, more than half the cycles ran in image bytes the decoder had
left as data, so no rewrite rule could reach them. Two decoder changes
now trace more of that code.

* Janus Ada helpers read a two- or three-byte argument after the CALL
  and store the advanced return address before doing anything else.
  Tracing now resumes after those bytes, which remain data. Before,
  it stopped at the CALL and missed the rest of the program.
* Van Valzah Pascal enters a procedure through `LD DE,proc` and a
  runtime CALL that ends in `EX DE,HL` and `JP (HL)`. The decoder
  follows the CALL target's straight-line code, tracking which register
  or stack slot holds the incoming DE. Only if the final JP (HL) uses
  that value does the constant become a code label. A nested CALL may
  change any register and must return with SP balanced.

`python3 test.py` checks both rules on small images, including helpers
that change DE or jump through an unrelated HL and so prove nothing.

Four ties improved at millisecond resolution: Van Valzah Pascal v1 and
v2 TTT used 4.94% fewer cycles, and Janus Ada 1.4.5 SIEVE and TTT used
4.24% and 0.28% fewer. The full comparison now has 305 faster runs,
66 ties and no slower runs. Janus E and MMI and Van Valzah MMI, already
faster, improved again. The local file `out/unchanged-pass5.csv` holds
paired times and cycle counts for the 70 previous ties.

Most of the remaining ties are interpreters. Transam and Oxford Pascal,
BASIC/Z and Clive Partridge BCPL dispatch through computed jumps whose
handlers may read the opcode, so their fetch loops cannot be shortened
in place. Mix C and Microsoft COBOL overwrite their own images at run
time, so tracing their hot addresses statically corrupts the programs.
BLS Pascal, COBOL and BASCOM spend most cycles in runtimes loaded
outside the COM image.

## Finding code behind indirect jumps

Direct tracing misses code that is reached only through `JP (HL)`,
`JP (IX)`, `JP (IY)` or a `RET` to a pushed address. It also misdecodes
inline data that follows a CALL to a runtime helper. `pointers.hxx`
finds both by executing decoded code symbolically. Registers, the stack
and 16-bit memory cells hold known or unknown values, and both sides of
every branch are followed within a step budget. It replaces the earlier
rule that followed only a procedure address passed in DE.

* **Pointer walks** start at each decoded `LD rr,nn` whose constant is
  an undecoded image address, and at each `LD HL,(nn)`. An address
  becomes code only when a walk jumps or returns to it, or when it is
  stored in a cell that some walk loads and jumps through. `LD SP`
  starts a fresh stack, so a continuation pushed after it is still
  followed. This finds SuperSoft Ada's continuation in BC, Arnor BCPL's
  `LD SP,HL` startup, Draco's jump cell, and the `LD HL,main` /
  `PUSH HL` / `RET` startup of Pro Pascal and Microsoft FORTRAN.
* **Return summaries** walk each CALL target with a marker return
  address. They record every offset from the marker that a path returns
  to, so a helper that always returns past N inline bytes keeps them as
  data, and tracing resumes after them.
* **Exact walks** handle helpers whose return depends on the inline
  bytes. When a summary takes its return address, reads through it and
  then jumps somewhere unknown, the decoder walks the helper again for
  that one call site. Reads through the return address come from the
  bytes after the CALL, and reads through other known pointers come
  from the image, except for bytes that decoded code stores to. Flags
  are tracked, so known conditions pick one branch. This decodes Pascal/MT
  and Pascal MT+ (an index byte selects a handler that skips a
  variable number of bytes), Modula-2 (a zero-terminated string scanned
  with CPIR), and Manx and Q/C switch tables (case targets become code).
* A helper that reads the bytes after its CALL and never returns to
  them, as for an inline string, stops tracing at the CALL. The walks
  themselves step over such helpers to their single known return, so
  an unresolved inline byte never becomes a code address.

Running `toolaudit.py` with these walks optimized every compiler,
assembler and linker that perfrun uses. That found five ways a walk could
mistake data for code, now guarded:

* The marker page for return addresses is chosen per image, so that no
  constant in the code can equal a marker. RML Algol's ARUN pushes
  `0FFFFh` as a stack sentinel, which matched the old fixed page.
* A target reached after LDIR, LDDR, LDI or LDD is ignored, since the
  program may have moved code there. Hochstrasser Modula-2 relocates
  itself this way.
* Writes through an SP-relative pointer (`LD HL,n` / `ADD HL,SP`) update
  the stack byte they address. A Whitesmith C helper rewrites a stack
  slot this way, and the stale slot had looked like a return address.
* Changing HL after `LD HL,(nn)` forgets that it came from the cell, so a
  table jump in Manx AS and LN no longer marks the cell as a jump cell.
* When a summary lists several returns and none at the CALL itself, an
  exact walk of that call site is tried.

Afterwards the audit passed all 495 cases. 24 cases differ only in a
runtime that a tool copies into its output: the 15 earlier ones, plus
BASIC/Z and Arnor BCPL runtimes that now contain optimized code.

Discovery runs after direct tracing and repeats up to 16 rounds, since
new code can expose new constants. It is skipped for Turbo Pascal,
whose layout is known. `python3 test.py` covers an index dispatch, an
inline string, a fresh-stack continuation, a jump cell, a helper that
never returns and a DE change that redirects the jump. It also covers a
cell load followed by arithmetic, a jump after a block move and a stack
slot rewritten through SP.

To measure coverage, every benchmark build in perfrun was profiled with
ntvcm and each executed address checked against the listings. With the
committed decoder, image bytes left as data took 6351 benchmark-percent
of cycles (the sum over benchmarks of the share of cycles spent in
undecoded image bytes). With these walks, that falls to 4574. 102
benchmarks improve and none gets worse. For example, Pro Pascal,
Microsoft FORTRAN and SuperSoft Ada SIEVE go from fully undecoded to
fully decoded, and Arnor BCPL SIEVE to 1.5% undecoded. Executed addresses that land inside a
decoded instruction, a sign of misdecoded data, fell from 71 benchmarks
to 26.

## License

[MIT License](LICENSE)
