# TalisMan 2.1

TalisMan Version 2.1
is a verification and analysis tool for AIG-based circuits.
It combines algebraic reasoning and SAT-based techniques using
CaDiCaL, FLINT, PBLib, and cmsgen.
PBLib and cmsgen are included in this repository,
CaDiCaL and FLINT have to be provided (see below).

For multipliers, TalisMan can certify its result as a Lean 4 file
(--certify-lean). The Lean library in lean/ checks it and derives
a theorem stating that the circuit in the input file multiplies,
see "Lean Certificates" below.

In the corresponding IJCAR'26 paper 
C. Hofstadler, D.Kaufmann, and C. Chen
Avoiding Big Integers: Parallel Multimodular Algebraic Verification of Arithmetic Circuits

we have used the version of TalisMan tagged ijcar26
and the following versions of the dependencies
CaDiCaL 2.2.0
FLINT 3.4.0
PBLib 1.2.1
cmsgen 1.0



------------------------------------------------------------
Prerequisites
------------------------------------------------------------

You need:

- CMake >= 3.16
- GCC or Clang (C++20)
- GMP (including its C++ interface gmpxx)
- FLINT 3
- CaDiCaL (built from source, see below)
- Lean 4 (only to check certificates, see "Lean Certificates")


Linux (Ubuntu):

    sudo apt install \
    build-essential \
    cmake \
    libgmp-dev \
    libflint-dev


macOS:

    brew install cmake git gmp flint


CaDiCaL:

    git clone https://github.com/arminbiere/cadical.git
    cd cadical && ./configure && make -j && cd ..


------------------------------------------------------------
Building
------------------------------------------------------------

Build cmsgen (included in includes/cmsgen):

    cmake -S includes/cmsgen -B build/cmsgen \
      -DBUILD_SHARED_LIBS=OFF -DMANPAGE=OFF -DNOZLIB=ON
    cmake --build build/cmsgen --target cmsgen CopyPublicHeaders -j

Configure (adapt the paths to CaDiCaL and FLINT):

    cmake -S . -B build \
      -DCADICAL_INCLUDE_DIR=/path/to/cadical/src \
      -DCADICAL_LIBRARY_DIR=/path/to/cadical/build \
      -DFLINT_INCLUDE_DIR=/usr/include \
      -DFLINT_LIBRARY=/usr/lib/x86_64-linux-gnu/libflint.so \
      -Dcmsgen_DIR=$PWD/build/cmsgen

Build:

    cmake --build build -j

The executable will be located at:

    build/talisman

Test:

    ./build/talisman examples/abc6.aig -mult-spec



If something goes wrong, remove the build directory
and repeat the steps above (including cmsgen):

    rm -rf build

------------------------------------------------------------
Usage
------------------------------------------------------------

    talisman <input-file> <spec-mode> [options]

Positional arguments:

    <input-file>      File containing the AIG graph
    <spec_file>       Custom specification file
                      (used when not using built-in specs)

Specification modes (choose one):

    -miter-spec       Use the miter specification
    -mult-spec        Use the multiplier specification
    -assert-spec      Use the assertion specification

If no built-in specification mode is used,
a custom specification file must be provided.

------------------------------------------------------------
General Options
------------------------------------------------------------

    -h, --help                Show help message and exit
    -v <int>                  Verbosity level (0..4)

    --custom-linalg <0|1>     Use custom linear algebra routines
                              Default: 1

    --primes <0|1>            Prime selection strategy
                              0 = structured
                              1 = random

    --reduction <0|1|2>       Reduction strategy
                              0 = hybrid (default)
                              1 = linear
                              2 = nonlinear

    --sc-depth <int>          Subcircuit depth (default: 2)

    --trust-abc               Trust the linear polynomial cache
                              (skip its SAT checks)

    --uniform-sampling <0|1>  Use uniform sampling (default: 1)

    --certify <file>          Write the algebraic (LPAC) certificate,
                              with the data of the LRAT-certified guessed
                              relations, as text to <file>

    --certify-lean <file>     Write a self-contained Lean 4 file to <file>,
                              see "Lean Certificates"

    Both need -mult-spec and are incompatible with --trust-abc.

------------------------------------------------------------
Examples
------------------------------------------------------------

Run multiplier specification:

    ./build/talisman input.aig -mult-spec

Use a custom specification file:

    ./build/talisman input.aig spec.txt

Increase verbosity:

    ./build/talisman input.aig -mult-spec -v 3

Trust the linear polynomial cache:

    ./build/talisman input.aig -mult-spec --trust-abc

Write a Lean certificate:

    ./build/talisman input.aig -mult-spec --certify-lean input.lean

------------------------------------------------------------
Lean Certificates
------------------------------------------------------------

With --certify-lean, TalisMan writes a Lean 4 file once the
multiplier is verified. It contains the bytes of the input file,
TalisMan's copy of the circuit, the algebraic certificate and,
for every linear relation guessed by simulation, an LRAT proof
from CaDiCaL that the relation holds. Check it with the Lean
library in lean/ (needs elan, Lean 4 and Mathlib are fetched):

    cd lean
    lake exe cache get
    lake build
    lake env lean ../input.lean

The file ends with the theorem Talisman.is_multiplier: for every
input assignment, the outputs of the circuit that Lean parses from
the bytes of the input file are the product of the two operands.
The check succeeds if Lean reports no error, and the axioms printed
at the end are propext, Classical.choice, Quot.sound and one
native_decide axiom. lean/README.md describes what is checked.

For the 64-bit multipliers in examples/ the file has 22 to 27 MB
and is checked in 6 to 17 s (for the 16-bit ones: 1 MB, 2 s).

If the run produced a relation that cannot be checked in Lean
(e.g. one whose coefficients are no small rationals), TalisMan
writes no file and exits with code 107.

Building the smoke tests of the certification (not part of the
default build):

    cmake --build build --target certify_sat_test lean_aig_test

------------------------------------------------------------
Notes
------------------------------------------------------------

- Adders are detected by TalisMan itself, ABC is no longer needed.
- If unexpected behaviour occurs, delete the build directory and rebuild.
- -mult-spec only supports multipliers whose operands have the same
  width. The operands are determined by simulation, other shapes
  (e.g. 16x12) are rejected with exit code 27.

------------------------------------------------------------
Exit Code
------------------------------------------------------------

    0      verified (Guess and Prove succeeded)
    1      not verified (Guess and Prove failed)
    other  error (wrong arguments, parsing error, ...), see the message
    27     -mult-spec: operands of different width (e.g. a 16x12
           multiplier), not supported
    105    --certify/--certify-lean together with --trust-abc
    106    the certificate file cannot be opened
    107    --certify-lean: the run produced a relation that cannot be
           checked in Lean, no file written
    108    --certify/--certify-lean without -mult-spec

On SIGINT, SIGTERM, SIGSEGV and SIGABRT a message is printed and
TalisMan is terminated by that signal (the shell reports 128 + signal
number, e.g. 130 for SIGINT and 143 for SIGTERM).

------------------------------------------------------------
Changes
------------------------------------------------------------

2.1
  - Lean certificates (--certify-lean) and LPAC certificates
    (--certify), checked by the Lean library in lean/
  - adders are detected by TalisMan itself, ABC is no longer needed;
    --no-trust-abc became --trust-abc
  - 64-bit multipliers (NN = 128) use 16 primes
  - -mult-spec rejects multipliers whose operands have different
    widths (exit code 27)
  - fixed a livelock when enlarging the subcircuit did not change it
  - the signal handler is async-signal-safe
  - exit codes are unique, 1 always means "not verified"
  - an error on a worker thread no longer leaves TalisMan hanging
  - builds with FLINT >= 3.4
  - works around a data race in CaDiCaL up to 3.0.x that, when
    CaDiCaL is compiled with GCC 15, made certification fail

2.0 (tagged ijcar26)
  - version used for the IJCAR'26 paper
