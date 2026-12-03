import Proofs.Foundations.Zeta
import Proofs.Imported.Compact.Main

/-!
# Proof of the claims of the book `RH.Books.Foundations`

Untrusted proof code. The first eight claims are proved from Mathlib (`Models`, `Series`, `Zeta`). The last one, the
Riemann hypothesis, is deduced from the compact edition's theorem `riemannHypothesis : RiemannHypothesis` (the
statement of Mathlib), through the identification of the book's zeta function with Mathlib's `riemannZeta`.
-/

namespace RH.Proofs.Foundations

/-- The claims of the book `RH.Books.Foundations`. -/
theorem claims : RH.Foundations.Claims where
  numbersExist := numbersExist
  integersUnique := integersUnique
  realsUnique := realsUnique
  castUnique := castUnique
  sumUnique := sumUnique
  expExistsUnique := expExistsUnique
  logExistsUnique := logExistsUnique
  zetaExistsUnique := zetaExistsUnique
  riemannHypothesis := fun N => riemannHypothesis N _root_.riemannHypothesis

end RH.Proofs.Foundations
