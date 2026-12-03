import Foundations
import Proofs.Foundations.Claims

/-- All claims of the book `Foundations` hold: the integers, the real numbers, the exponential function, the
logarithm and the Riemann zeta function exist and are unique, and every zero of the zeta function in the critical
strip has real part `1/2`. The claims are stated in `Foundations.lean`; this is the only place where the proofs
are used. -/
theorem RH.claims : RH.Foundations.Claims := RH.Proofs.Foundations.claims
