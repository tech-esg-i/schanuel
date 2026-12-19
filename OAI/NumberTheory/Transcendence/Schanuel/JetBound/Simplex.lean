/- Supplement to the OpenAI library. Counting plane variables and transverse variables. See upstream/ORIGIN.md. -/
module

public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting plane and transverse variables

The full count uses the partition by transverse monomial. A finite
convolution also evaluates smaller cutoffs with no boundary estimate.
-/
@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex

/-- Number of monomials in q variables through degree d. -/
def size (q d : ℕ) : ℕ := (d+q).choose q

@[simp] theorem zero (d : ℕ) : size 0 d = 1 := Nat.choose_zero_right _

theorem pos (q d : ℕ) : 0 < size q d := Nat.choose_pos (by omega)

theorem mono (q : ℕ) {a b : ℕ} (ab : a ≤ b) : size q a ≤ size q b :=
  Nat.choose_le_choose _ (Nat.add_le_add_right ab _)

theorem step (q d : ℕ) : size (q+1) d * (q+1) = size q d * (d+q+1) := by
  unfold size
  rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, Nat.mul_comm]

/-- Each factor has its own spare unit. A shift up to K−1 is free. -/
theorem dilate (q : ℕ) {w d K : ℕ} (hk : 1 ≤ K) (hw : w+1 ≤ K*(d+1)) :
    size q w ≤ K^q * size q d := by
  induction q with
  | zero => simp
  | succ q ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
    rw [step, Nat.mul_assoc (_^_), step, pow_succ]
    calc
      _ ≤ (K^q * size q d) * (K * (d+q+1)) := by
        apply Nat.mul_le_mul ih
        rw [show d+q+1 = d+1+q by omega, Nat.mul_add, show w+q+1 = w+1+q by omega]
        exact Nat.add_le_add hw (Nat.le_mul_of_pos_left q hk)
      _ = _ := by ring

/-- Count a simplex with q of its n coordinates marked. -/
theorem split {n q : ℕ} (hq : q ≤ n) (w : ℕ) :
    size n w * n.choose q = size q w * size (n-q) (w+q) := by
  unfold size
  rw [← Nat.choose_symm hq, Nat.choose_mul (Nat.sub_le n q),
    show n-(n-q) = q by omega, show w+n-(n-q) = w+q by omega,
    show w+q+(n-q) = w+n by omega, mul_comm]

/-- Width accumulated strictly before order x. -/
def prefixWidth (n x : ℕ) : ℕ := if x = 0 then 0 else size n (x-1)

theorem width_step {n : ℕ} (hn : 0 < n) (x : ℕ) :
    prefixWidth n (x+1) = prefixWidth n x + size (n-1) x := by
  cases n with
  | zero => omega
  | succ n =>
    cases x with
    | zero => simp [prefixWidth, size]
    | succ x =>
      simp only [prefixWidth,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,size]
      rw [Nat.add_succ (x+1),Nat.choose_succ_succ, Nat.add_comm _ ((x+1+n).choose (n+1)),
        show x+1+n=x+(n+1) by omega]

/-- Add the dimensions from l through l+b−1. -/
theorem sum_width {n : ℕ} (hn : 0 < n) (l b : ℕ) :
    prefixWidth n l + (∑ i ∈ Finset.range b, size (n-1) (l+i)) =
      prefixWidth n (l+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← add_assoc, width_step hn]

/-- Sum any consecutive group of orders, keeping the exact endpoints. -/
theorem interval {n : ℕ} (hn : 0 < n) (A F h l b : ℕ) (c : ℕ → ℕ)
    (lo : ∀ j, A ≤ c j * F + size (n-1) (j+h)) :
    b*A + prefixWidth n (l+h) ≤
      (∑ i ∈ Finset.range b, c (l+i))*F + prefixWidth n (l+b+h) := by
  have a := Finset.sum_le_sum (s:=Finset.range b) fun i _ => lo (l+i)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
    Finset.sum_add_distrib,← Finset.sum_mul, Nat.add_right_comm l _ h] at a
  rw [Nat.add_right_comm l b h, ← sum_width hn (l+h) b, ← add_assoc,
      Nat.add_right_comm _ (prefixWidth _ _)]
  exact Nat.add_le_add_right a _

theorem aggregate {n : ℕ} (hn : 0 < n) (A F h m : ℕ) (c : ℕ → ℕ)
    (lo : ∀ j, A ≤ c j * F + size (n-1) (j+h)) :
    (m+1)*A ≤ (∑ j ∈ Finset.range (m+1), c j)*F + size n (m+h) := by
  have a := interval hn A F h 0 (m+1) c lo
  simp only [zero_add,Nat.add_right_comm m 1 h, prefixWidth, Nat.succ_ne_zero,
    ite_false,Nat.add_sub_cancel] at a
  exact (Nat.le_add_right ..).trans a

/-- Count starting columns. The extra s degrees are
reserved for the plane. The second argument of N is the transverse cutoff. -/
def slices (q r h s : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (q+1), Nat.multichoose s (q-i) * size (i+r) h

theorem no_extra (q r h : ℕ) : slices q r h 0 = size (q+r) h := by
  unfold slices
  rw [Finset.sum_range_succ]
  have a : ∀ i ∈ Finset.range q, Nat.multichoose 0 (q-i) * size (i+r) h = 0 := by
    intro i hi
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)))
    simp [hj]
  simp [Finset.sum_eq_zero a]

/-- Pascal recurrence in the number of spare plane degrees. -/
theorem next_slice (q r h s : ℕ) :
    slices (q+1) r h (s+1) = slices (q+1) r h s + slices q r h (s+1) := by
  unfold slices
  rw [Finset.sum_range_succ _ (q+1), Finset.sum_range_succ _ (q+1),
    Nat.sub_self, Nat.multichoose_zero_right, Nat.multichoose_zero_right,
    Nat.add_right_comm _ (1 * _), ← Finset.sum_add_distrib]
  apply congrArg (· + _)
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.succ_sub this,Nat.multichoose_succ_succ,add_mul]

/-- Translating the degree by s gives the plane expansion used in each slice. -/
theorem translate (q x s : ℕ) : size q (x+s) = slices q 0 x s := by
  induction s generalizing q with
  | zero => simp [no_extra]
  | succ s ih =>
    induction q with
    | zero => simp [slices]
    | succ q hq =>
      rw [next_slice, ← ih, ← hq]
      unfold size
      rw [← Nat.add_assoc,show x+(s+1)+q=x+s+(q+1) by omega,
          Nat.choose_succ_succ, Nat.add_comm _ ((x+s+(q+1)).choose (q+1))]

/-- Two independent degree-d simplices are at most binom(n,q) times as large
as the ambient simplex. -/
theorem product_le {n q : ℕ} (hq : q ≤ n) (d : ℕ) :
    size q d * size (n-q) d ≤ size n d * n.choose q := by
  rw [split hq]
  exact Nat.mul_le_mul_left _ (mono _ (Nat.le_add_right ..))

/-- All shifts are allowed. Cancel the ambient dimension after a single
dilation. m and d can be chosen independently subject to the displayed test. -/
theorem full_count {n q d m C L k : ℕ} (hq : q ≤ n) (hk : 1 ≤ k)
    (scale : m+d+1 ≤ k*(d+1)) (room : L*d + k^n ≤ m)
    (lo : (m+1)*size n d ≤ C * size (n-q) d + size n (m+d)) :
    (L*d+1) * size q d ≤ C * n.choose q := by
  have a : (L*d+1)*size n d ≤ C * size (n-q) d := by
    have b := Nat.mul_le_mul_right (size n d) (Nat.add_le_add_left room 1)
    rw [show 1+(L*d+k^n)=L*d+1+k^n by omega, Nat.add_comm 1 m,add_mul] at b
    exact Nat.le_of_add_le_add_right
      (b.trans (lo.trans (Nat.add_le_add_left (dilate n hk scale) _)))
  apply Nat.le_of_mul_le_mul_right _ (pos n d)
  calc
    _ = (L*d+1)*size n d * size q d := by ring
    _ ≤ C * size (n-q) d * size q d := Nat.mul_le_mul_right _ a
    _ = C * (size q d * size (n-q) d) := by ring
    _ ≤ C * (size n d * n.choose q) := Nat.mul_le_mul_left _ (product_le hq d)
    _ = _ := by ring

/-- One explicit pair. It uses only the ambient dimension and a positive L. -/
def degree (n L : ℕ) := ((2*L+1)^n - 1)/L + 1

theorem enough (n : ℕ) {L : ℕ} (hL : 0 < L) :
    let d := degree n L
    (2*L*d+d+1 ≤ (2*L+1)*(d+1)) ∧ L*d+(2*L+1)^n ≤ 2*L*d := by
  intro d
  have a : (2*L+1)^n ≤ L*d := by
    have h := Nat.div_add_mod ((2*L+1)^n-1) L
    have h' := Nat.mod_lt ((2*L+1)^n-1) hL
    dsimp [d,degree]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [show 2*L*d= L*d+L*d by ring, show (2*L+1)*(d+1)=L*d+L*d+d+2*L+1 by ring]
  omega

/-- Evaluate a simplex via q successive products instead of Pascal recursion. -/
def fast (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | q+1 => fast d q * (d+q+1) / (q+1)

theorem size_fast (q d : ℕ) : size q d = fast d q := by
  induction q with
  | zero => simp [fast]
  | succ q ih =>
    rw [fast, ← ih, ← step, Nat.mul_div_cancel _ (Nat.succ_pos _)]


/-- Conservative integer lower bound for a group of b consecutive orders. -/
def gain (n q d l b h : ℕ) :=
  (b * slices q (n-q) h (d-h) + prefixWidth n (l+h) - prefixWidth n (l+b+h)) /
    size (n-q) h

/-- Shifts can be chosen separately in each group. -/
theorem grouped {n : ℕ} (hn : 0 < n) (q d b k : ℕ) (c H : ℕ → ℕ)
    (cap : ∀ i < k, H i ≤ d)
    (lo : ∀ h, h ≤ d → ∀ j, slices q (n-q) h (d-h) ≤
      c j * size (n-q) h + size (n-1) (j+h)) :
    (∑ i ∈ Finset.range k, gain n q d (i*b) b (H i)) ≤
      ∑ j ∈ Finset.range (k*b), c j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul,Finset.sum_range_add]
    apply Nat.add_le_add (ih fun i hi => cap _ (Nat.lt_succ_of_lt hi))
    have e := interval hn _ _ _ (k*b) b c (lo _ (cap k (Nat.lt_succ_self _)))
    unfold gain
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (size _ _)]; exact Nat.sub_le_of_le_add e)

/-- Simple choices for the nine groups in dimension three. -/
def shifts : ℕ → ℕ → ℕ
  | 0, _ => 5000
  | 1, i => 1000+450*i
  | 2, i => 200+300*i
  | _, _ => 0

private def fold (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => fold f i + f i

private theorem compute (f : ℕ → ℕ) (b : ℕ) :
    (∑ i ∈ Finset.range b, f i) = fold f b := by
  induction b with
  | zero => simp [fold]
  | succ b ih => rw [Finset.sum_range_succ,ih,fold]

private theorem multi (s q : ℕ) :
    Nat.multichoose s q = if s = 0 then (if q = 0 then 1 else 0) else fast (s-1) q := by
  cases s with
  | zero => cases q <;> simp
  | succ s =>
    simp only [Nat.multichoose_eq,Nat.succ_ne_zero,ite_false,← size_fast]
    simp [size,Nat.succ_add]

/-- The finite test uses only integers and kernel reduction. -/
theorem example_three {q : ℕ} (hq : q ≤ 3) :
    (∀ i < 9, shifts q i ≤ 5000) ∧
    (16*(q+1)-1) * 5000 * size q 5000 <
      (∑ i ∈ Finset.range 9, gain 3 q 5000 (i*20000) 20000 (shifts q i)) * (q+1) := by
  constructor
  · intro i hi
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [shifts] <;> omega
  · simp only [gain,slices,prefixWidth,size_fast,compute,multi]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl|rfl <;>
      decide +kernel

end OAI.NumberTheory.Transcendence.Schanuel.JetBound.Simplex
