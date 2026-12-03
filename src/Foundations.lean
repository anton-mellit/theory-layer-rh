/-!
# Book: the Riemann hypothesis

This file imports nothing. It does not use Lean's numbers (`Nat`, `Int`), and it does
not use Lean's arithmetic notation: the symbols `0`, `1`, `+`, `-`, `*`, `<`, `≤` are redefined at the start.

Everything is introduced abstractly, by its characteristic property:

* the integers `ℤ`: an ordered commutative ring in which every non-empty set of positive elements has a least one;
* the real numbers `ℝ`: an ordered field in which every non-empty set bounded above has a least upper bound;
* the complex numbers: pairs of real numbers;
* the sum of a series, the exponential function, the logarithm, analytic functions, the zeta function: each is a
  *property* (`HasSum m a L`, `IsExp E`, `IsLog E x y`, `IsAnalyticAt f z`, `IsZeta ζ`), never a formula with a
  default value. There is no division and no "sum of a divergent series".

The claims at the end say that these objects exist, and that every zero of the zeta function in the critical strip
has real part `1/2`.
-/

namespace RH.Foundations

/-! ## There is exactly one -/

/-- There is exactly one `x` with the property `P`: some `x` has it, and every `y` which has it is equal to `x`. -/
def ExistsUnique.{u} {α : Sort u} (P : α → Prop) : Prop := ∃ x, P x ∧ ∀ y, P y → y = x

/-- `∃! x, P x` and `∃! x : α, P x` are notation for `ExistsUnique fun x => P x`. -/
local syntax "∃! " ident (" : " term)? ", " term : term
local macro_rules
  | `(∃! $x:ident, $p) => `(ExistsUnique fun $x => $p)
  | `(∃! $x:ident : $t, $p) => `(ExistsUnique fun ($x : $t) => $p)

/-! ## Arithmetic and its notation

The symbols `0`, `1`, `+`, `-`, `*`, `<`, `≤` are redefined here. In this file they do not have the meaning of
Lean's library: they stand for the operations of the structures below, and nothing else. -/

/-- A type with two elements `zero`, `one` and operations `add`, `neg`, `mul`. -/
class Arithmetic (A : Type) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A

/-- A type with a relation `lt`. -/
class Order (A : Type) where
  lt : A → A → Prop

local infixl:65 (priority := high) " + " => Arithmetic.add
local infixl:70 (priority := high) " * " => Arithmetic.mul
local prefix:75 (priority := high) "-" => Arithmetic.neg
/-- `a - b` is `a + (-b)`. -/
local notation:65 (priority := high) a:65 " - " b:66 => Arithmetic.add a (Arithmetic.neg b)
local infix:50 (priority := high) " < " => Order.lt
/-- `a ≤ b` means `a < b` or `a = b`. -/
local notation:50 (priority := high) a:51 " ≤ " b:51 => (Order.lt a b ∨ a = b)

/-- `0` is `Arithmetic.zero` and `1` is `Arithmetic.one`. -/
local macro_rules
  | `(0) => `(Arithmetic.zero)
  | `(1) => `(Arithmetic.one)

/-! ## Ordered rings -/

/-- An ordered commutative ring. -/
class OrderedRing (A : Type) extends Arithmetic A, Order A where
  add_assoc : ∀ a b c : A, a + b + c = a + (b + c)
  add_comm : ∀ a b : A, a + b = b + a
  add_zero : ∀ a : A, a + 0 = a
  add_neg : ∀ a : A, a + -a = 0
  mul_assoc : ∀ a b c : A, a * b * c = a * (b * c)
  mul_comm : ∀ a b : A, a * b = b * a
  mul_one : ∀ a : A, a * 1 = a
  mul_add : ∀ a b c : A, a * (b + c) = a * b + a * c
  lt_irrefl : ∀ a : A, ¬ a < a
  lt_trans : ∀ a b c : A, a < b → b < c → a < c
  lt_total : ∀ a b : A, a < b ∨ a = b ∨ b < a
  add_lt_add : ∀ a b c : A, a < b → a + c < b + c
  mul_pos : ∀ a b : A, 0 < a → 0 < b → 0 < a * b
  zero_lt_one : (0 : A) < 1

/-- **The integers**: an ordered commutative ring in which every non-empty set of positive elements has a least
element. -/
class Integers (Z : Type) extends OrderedRing Z where
  wellOrdered : ∀ S : Z → Prop, (∃ n, S n) → (∀ n, S n → 0 < n) → ∃ m, S m ∧ ∀ n, S n → m ≤ n

/-- **The real numbers**: an ordered field in which every non-empty set bounded above has a least upper bound. -/
class Reals (R : Type) extends OrderedRing R where
  /-- Every non-zero element has an inverse. -/
  exists_inv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1
  /-- Every non-empty set bounded above has a least upper bound. -/
  complete : ∀ S : R → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) →
    ∃ c, (∀ x, S x → x ≤ c) ∧ ∀ b, (∀ x, S x → x ≤ b) → c ≤ b

/-- **A number system**: integers, real numbers, and the inclusion of the integers into the real numbers. -/
structure NumberSystem where
  /-- The integers. -/
  Z : Type
  /-- The real numbers. -/
  R : Type
  [integers : Integers Z]
  [reals : Reals R]
  /-- The inclusion `ℤ → ℝ`. -/
  cast : Z → R
  cast_one : cast 1 = 1
  cast_add : ∀ m n, cast (m + n) = cast m + cast n

attribute [instance] NumberSystem.integers NumberSystem.reals

/-! ## Complex numbers -/

/-- **The complex numbers** over the real numbers `R`: pairs `(re, im)`. -/
structure Complex (R : Type) where
  re : R
  im : R

namespace Complex

variable {R : Type} [Reals R]

/-- A real number as a complex number. -/
def ofReal (x : R) : Complex R := ⟨x, 0⟩

/-- Arithmetic of complex numbers: `(a, b) + (c, d) = (a + c, b + d)`, `-(a, b) = (-a, -b)`,
`(a, b) * (c, d) = (a c - b d, a d + b c)`, with `0 = (0, 0)` and `1 = (1, 0)`. -/
instance : Arithmetic (Complex R) where
  zero := ofReal 0
  one := ofReal 1
  add z w := ⟨z.re + w.re, z.im + w.im⟩
  neg z := ⟨-z.re, -z.im⟩
  mul z w := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- The square of the absolute value: `|z|² = re² + im²`. -/
def normSq (z : Complex R) : R := z.re * z.re + z.im * z.im

end Complex

section

variable (N : NumberSystem)

/-- The complex numbers of the number system `N`. -/
abbrev NumberSystem.C : Type := Complex N.R

/-! ## Convergent series -/

/-- `S` is the sequence of partial sums of the series `a m + a (m + 1) + a (m + 2) + …`, which starts at the
index `m`: `S m = 0` and `S (n + 1) = S n + a n` for `n ≥ m`. So `S n = a m + … + a (n − 1)`. -/
def IsPartialSums (m : N.Z) (a S : N.Z → N.C) : Prop :=
  S m = 0 ∧ ∀ n : N.Z, m ≤ n → S (n + 1) = S n + a n

/-- The sequence `S n` tends to `L` as `n → ∞`: for every `ε > 0` there is `n₀` with `|S n − L|² < ε` for
all `n ≥ n₀`. -/
def TendsTo (S : N.Z → N.C) (L : N.C) : Prop :=
  ∀ ε : N.R, 0 < ε → ∃ n₀ : N.Z, ∀ n, n₀ ≤ n → (S n - L).normSq < ε

/-- **The series `a m + a (m + 1) + a (m + 2) + …` converges, with sum `L`.** -/
def HasSum (m : N.Z) (a : N.Z → N.C) (L : N.C) : Prop :=
  ∃ S, IsPartialSums N m a S ∧ TendsTo N S L

/-! ## Power series and analytic functions -/

/-- `q n = hⁿ` for `n ≥ 0`: `q 0 = 1` and `q (n + 1) = q n · h`. -/
def IsPowers (h : N.C) (q : N.Z → N.C) : Prop :=
  q 0 = 1 ∧ ∀ n : N.Z, 0 ≤ n → q (n + 1) = q n * h

/-- **The power series `c 0 + c 1 · h + c 2 · h² + …` converges, with sum `L`.** -/
def HasPowerSeriesSum (c : N.Z → N.C) (h L : N.C) : Prop :=
  ∃ q, IsPowers N h q ∧ HasSum N 0 (fun n => c n * q n) L

/-- **`f` is analytic at `z`**: there are coefficients `c` and a radius `r > 0` such that
`f w = c 0 + c 1 (w − z) + c 2 (w − z)² + …` for every `w` with `|w − z|² < r`. -/
def IsAnalyticAt (f : N.C → N.C) (z : N.C) : Prop :=
  ∃ c, ∃ r : N.R, 0 < r ∧ ∀ w : N.C, (w - z).normSq < r → HasPowerSeriesSum N c (w - z) (f w)

/-- **`f` is analytic on `U`**: it is analytic at every point of `U`. -/
def IsAnalyticOn (U : N.C → Prop) (f : N.C → N.C) : Prop :=
  ∀ z, U z → IsAnalyticAt N f z

/-! ## The exponential function and the logarithm -/

/-- `c n = 1 / n!` for `n ≥ 0`: `c 0 = 1` and `(n + 1) · c (n + 1) = c n`. -/
def IsInverseFactorials (c : N.Z → N.C) : Prop :=
  c 0 = 1 ∧ ∀ n : N.Z, 0 ≤ n → Complex.ofReal (N.cast (n + 1)) * c (n + 1) = c n

/-- **`E` is the exponential function**: `E z = 1 + z + z²/2! + z³/3! + …` for every complex `z`. -/
def IsExp (E : N.C → N.C) : Prop :=
  ∃ c, IsInverseFactorials N c ∧ ∀ z, HasPowerSeriesSum N c z (E z)

/-- **`y` is a logarithm of the real number `x`**: `y` is real and `exp y = x`. -/
def IsLog (E : N.C → N.C) (x y : N.R) : Prop :=
  E (Complex.ofReal y) = Complex.ofReal x

/-! ## The zeta function -/

/-- `a n = n⁻ˢ = exp (−s log n)` for every integer `n ≥ 1`. -/
def IsDirichletTerms (E : N.C → N.C) (s : N.C) (a : N.Z → N.C) : Prop :=
  ∀ n : N.Z, 0 < n → ∃ y : N.R, IsLog N E (N.cast n) y ∧ a n = E (-(s * Complex.ofReal y))

/-- **`ζ` is the Riemann zeta function**: it is analytic on the complex plane without the point `1`, and
`ζ s = 1⁻ˢ + 2⁻ˢ + 3⁻ˢ + …` for `Re s > 1`, where the powers `n⁻ˢ` are formed with the exponential function `E`. -/
def IsZeta (ζ : N.C → N.C) : Prop :=
  IsAnalyticOn N (fun s => s ≠ 1) ζ ∧
    ∃ E, IsExp N E ∧ ∀ s : N.C, 1 < s.re → ∃ a, IsDirichletTerms N E s a ∧ HasSum N 1 a (ζ s)

end

/-! ## Claims -/

/-- `f : A → B` is a ring homomorphism: `f 1 = 1`, `f (a + b) = f a + f b` and `f (a * b) = f a * f b`. -/
def IsRingHom {A B : Type} [Arithmetic A] [Arithmetic B] (f : A → B) : Prop :=
  f 1 = 1 ∧ (∀ a b, f (a + b) = f a + f b) ∧ ∀ a b, f (a * b) = f a * f b

/-- The integers are unique: between any two models there is exactly one ring homomorphism. (Applied in both
directions, this gives an isomorphism: the composition is the only homomorphism from a model to itself, the
identity.) -/
def IntegersUnique (N N' : NumberSystem) : Prop := ∃! f : N.Z → N'.Z, IsRingHom f

/-- The real numbers are unique: between any two models there is exactly one ring homomorphism. -/
def RealsUnique (N N' : NumberSystem) : Prop := ∃! f : N.R → N'.R, IsRingHom f

section

variable (N : NumberSystem)

/-- The inclusion of the integers into the real numbers is unique. -/
def CastUnique : Prop := ∀ f : N.Z → N.R, f 1 = 1 → (∀ m n, f (m + n) = f m + f n) → f = N.cast

/-- A series has at most one sum. -/
def SumUnique : Prop := ∀ (m : N.Z) (a : N.Z → N.C) (L L' : N.C), HasSum N m a L → HasSum N m a L' → L = L'

/-- There is exactly one exponential function. -/
def ExpExistsUnique : Prop := ∃! E, IsExp N E

/-- Every positive real number has exactly one logarithm. -/
def LogExistsUnique : Prop := ∀ x : N.R, 0 < x → ∃! y, ∀ E, IsExp N E → IsLog N E x y

/-- The zeta function has exactly one value at every `s ≠ 1`. (This says that a zeta function exists, since
otherwise every `w` would qualify, and that any two zeta functions agree away from `1`.) -/
def ZetaExistsUnique : Prop :=
  ∀ s : N.C, s ≠ 1 → ∃! w, ∀ ζ, IsZeta N ζ → ζ s = w

/-- **The Riemann hypothesis**: every zero `s` of the zeta function with `0 < Re s < 1` has `Re s = 1/2`
(written `Re s + Re s = 1`). -/
def RiemannHypothesis : Prop :=
  ∀ s : N.C, 0 < s.re → s.re < 1 → ∀ ζ, IsZeta N ζ → ζ s = 0 → s.re + s.re = 1

end

/-- What this book claims and does not prove: a number system exists and is unique; in every number system a series
has at most one sum, the exponential function, logarithms and the zeta function exist and are unique, and the
Riemann hypothesis holds. -/
structure Claims : Prop where
  numbersExist : Nonempty NumberSystem
  integersUnique : ∀ N N', IntegersUnique N N'
  realsUnique : ∀ N N', RealsUnique N N'
  castUnique : ∀ N, CastUnique N
  sumUnique : ∀ N, SumUnique N
  expExistsUnique : ∀ N, ExpExistsUnique N
  logExistsUnique : ∀ N, LogExistsUnique N
  zetaExistsUnique : ∀ N, ZetaExistsUnique N
  riemannHypothesis : ∀ N, RiemannHypothesis N

end RH.Foundations
