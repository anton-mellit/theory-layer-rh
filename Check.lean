import Main

/-! The check of the result. Run, after `lake build`:  lake env lean Check.lean

Expected output:

  RH.claims : RH.Foundations.Claims
  'RH.claims' depends on axioms: [propext, Classical.choice, Quot.sound]

The first line: the theorem of `src/Main.lean` states the claims of the book `src/Foundations.lean`.
The second line: its proof uses only Lean's three standard axioms. A gap anywhere in the proofs (`sorry`) or an
added axiom would appear in this list. -/

#check (RH.claims : RH.Foundations.Claims)
#print axioms RH.claims
