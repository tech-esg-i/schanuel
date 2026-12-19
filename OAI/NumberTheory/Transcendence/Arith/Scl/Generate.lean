module

-- MathDB adaptation. The mathematical lemmas are retained without the upstream proof automation.

public import OAI.NumberTheory.Transcendence.Arith.Scl.Rules

/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

public section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem zero (d : ℝ) : d * 0 = 0 := mul_zero d
theorem neg (d x y : ℝ) (e : d * x = y) : d * (-x) = -y := by rw [mul_neg, e]

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem scaleR (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (x * n) = n * y :=
  by rw [mul_comm x]; exact scale d n x y e
theorem nat (d : ℝ) (n : Nat) (y : ℝ) (e : d * 1 = y) : d * n = n * y :=
  by simpa using scale d n 1 y e

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gap (x y : ℝ) : y = x + (y - x) := (add_sub_cancel _ _).symm
theorem gapL (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    a = b + -(d * (y - x)) := by rw [mul_sub, e, f]; ring

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
