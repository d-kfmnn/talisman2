# Lean checker for TalisMan certificates

This directory is a Lean 4 library (`PacSat`) that checks the files written
by `talisman --certify-lean`. It contains the modules of PacSat
(https://github.com/d-kfmnn/amulet2-lean, directory `lean/`) that TalisMan's
certificates need: the AIG semantics and the AIGER parser, the checker for
algebraic (LPAC) certificates, the LRAT checker for the guessed linear
relations, and the composition into one statement about the input file.

## Building

Lean is installed with [elan](https://github.com/leanprover/elan); the
version (`lean-toolchain`) and the Mathlib version (`lakefile.toml`) are
pinned. In this directory:

    lake exe cache get    # download a prebuilt Mathlib (otherwise lake builds it, which takes long)
    lake build            # build the library

## Checking a certificate

    talisman mult.aig -mult-spec --certify-lean mult.lean
    cd lean && lake env lean ../mult.lean

The file ends with

```lean
theorem is_multiplier (i : Nat → Bool) :
    (BitVec.ofBoolListLE ((outIdx original).map (original.sig i))).toNat
      = (BitVec.ofBoolListLE (original.aBits.toList.map (original.sig i))).toNat
        * (BitVec.ofBoolListLE (original.bBits.toList.map (original.sig i))).toNat := by
  talisman circuit gax grec ppLits cert

#print axioms is_multiplier
```

and the check succeeds if Lean reports no error and the axioms are

    'Talisman.is_multiplier' depends on axioms: [propext,
     Classical.choice,
     Quot.sound,
     is_multiplier._native.native_decide.ax_1_1]

`sorryAx` in this list, or an error, means the certificate was not accepted.

## What is checked

`original` is the circuit that Lean parses from `fileHex`, the bytes of the
input file. The theorem says that for every input assignment `i`, the outputs
of that circuit, read as an unsigned number, are the product of the two
operands `aBits` and `bBits`. AIGER does not record which inputs form which
operand, so TalisMan writes the operand layout into the file, and the
statement is about that layout.

The tactic `talisman` reduces the theorem to one Boolean check, evaluated by
`native_decide`:

- `circuit`, TalisMan's copy of the circuit (with its output-buffer and
  partial-product gates), agrees with `original` (`fileMatchesTM`),
- each axiom of the certificate is the polynomial of a gate of `circuit`, or
  a guessed linear relation (`grec`) whose LRAT refutation, over the CNF of
  its subcircuit, is checked by the LRAT checker of `bv_decide`,
- the algebraic certificate `cert` derives the multiplier specification from
  these axioms.

The trusted base is the Lean kernel and, because of `native_decide`, the Lean
compiler.
