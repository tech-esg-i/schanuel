/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Packet
public import OAI.NumberTheory.Transcendence.Schanuel.Counterexample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Single-scale packets from sheets

Given a counterexample, invoke sheets (on the coordinates), stations
(on the logarithms), and the product-formula service. Choose the
parameters and a recurrent pivot set. This gives a sequence of
single-scale datasets (`ScalePacket`). We keep the distinguished moving
coordinate equal to its original value.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Approximation

open PolynomialGap Orbit Places Filter

variable {ι : Type} {K : IntermediateField ℚ ℂ}

local notation "τ" => 2 * (Real.pi : ℂ) * Complex.I

@[expose] public section

abbrev Pivots (J : Finset ι) := Option (↥J)

/-- One scale's data towards building a ApproxData.
`c` controls sizes and will eventually tend to zero.
-/
structure ScalePacket (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι)
    (J : Finset ι) (η c : ℝ) where
  k : ℕ
  large : 2 ≤ k
  d : ℕ
  depth : (k : ℝ)^η ≤ 2^d ∧ 2^d ≤ (k : ℝ)^(2*η)
  p : ℕ
  pos : 0 < p
  W : Matrix (Option ι) (Pivots J) ℤ
  pivot (j) : W (col J j) j = p
  offdiag {j j'} : j ≠ j' → W (col J j) j' = 0
  p_size : (p : ℝ) ≤ (k : ℝ)^c
  W_size (i j) : |(W i j : ℝ)| ≤ (k : ℝ)^c

  μ : Law
  approved : good μ
  event : (Pivots J → ℤ) → Set Arch
  mass (u) : (k : ℝ)^(2*η-1) ≤ μ.mass (event u)
  center : 1 ∈ event 0
  fixes {u σ} : σ ∈ event u → σ Complex.I = Complex.I

  sample : K → ℂ
  moves : sample (y i₀) = y i₀
  height : ∀ a ∈ Set.range y ∪ Set.range z, μ.h (sample a) ≤ (k : ℝ)^c
  close {u σ} : σ ∈ event u → ∀ a ∈ Set.range y ∪ Set.range z,
    dist (σ (sample a)) a ≤ Real.exp (-((k : ℝ)^(1+2*η)))
  rel (i) : (p : ℂ) * sample (z i) = ∑ j, (W i j : ℂ) * sample (z (col J j))

  L : Arch → Option ι → ℂ
  period {u σ} : σ ∈ event u → L σ none = τ
  exp {u σ} : σ ∈ event u → ∀ i, Complex.exp (L σ i) = σ (sample (y i))
  L_close {u σ} : σ ∈ event u → ∀ i,
    dist (L σ i) (z i) ≤ Real.exp (-((k : ℝ)^(1+η)))
  linear {u σ} : σ ∈ event u → ∀ i,
    (p : ℂ) * L σ i = ∑ j, (W i j : ℂ) * L σ (col J j)
  shoot {u σ} : σ ∈ event u → ∀ i,
    σ (Complex.exp ((L 1 i + τ * (W.mulVec u i : ℂ)) / 2^d)) =
      Complex.exp (L σ i / 2^d)

end

private lemma fixed {d : ℕ} (hd : 2 ≤ d) (σ : Arch) (m : ℤ)
    (h : σ (Complex.exp ((τ + τ * (4*m)) / 2^d)) = Complex.exp (τ / 2^d)) :
    σ Complex.I = Complex.I := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
  have raise (x : ℂ) : Complex.exp (x / 2^(2+e)) ^ (2^e : ℕ) = Complex.exp (x / 4) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have H : σ (Complex.exp ((τ + τ * (4*m))/4)) = Complex.exp (τ/4) := by
    rw [← raise, ← raise, map_pow, h]
  have eq : Complex.exp (τ / 4) = Complex.I := by
    rw [show τ / 4 = (Real.pi:ℂ) / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [add_div, Complex.exp_add, show τ * (4*m)/4 = m * τ by ring, Complex.exp_int_mul,
    Complex.exp_two_pi_mul_I, one_zpow, mul_one, eq] at H
  exact H

section

variable {good : Law → Prop} {y z : Option ι → K} {i₀ : Option ι} {η c : ℝ}
variable {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}

@[expose] public section

/-- Preserve the orbit witness used to make this particular packet, including
the action on every conjugate. The common factor four fixes the period. -/
def FromOrbit (S : Family x idx) (ℓ : K → t) (n : ℕ) {J : Finset ι}
    (P : ScalePacket good y z i₀ J η c) : Prop :=
  ∃ (R : ℕ) (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R), s.J = J ∧
    P.p = 4*s.p ∧ HEq P.W ((4:ℤ) • s.W) ∧
    P.L = (fun σ : Arch => s.L (σ ∘ x ∘ idx)) ∧
    HEq P.event (fun u : Pivots s.J → ℤ => packet s P.d ((4:ℤ) • u))

end

private def build_day (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx)
    {n R d : ℕ} (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R)
    (μ : Law) (approved : good μ)
    (mass : ∀ u, (S.k n : ℝ)^(2*η-1) ≤ μ.mass (packet s d u))
    (height : ∀ i, μ.h (S.w n (x ∘ idx) i) ≤ (S.k n : ℝ)^c)
    (size : 4 * (R : ℝ) ≤ (S.k n : ℝ)^c)
    (depth : (S.k n : ℝ)^η ≤ 2^d ∧ 2^d ≤ (S.k n : ℝ)^(2*η))
    (hd : 2 ≤ d) (margin : 2*η ≤ S.ξ) :
    ScalePacket good y z i₀ s.J η c := by
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have cball := Metric.mem_ball_self (x := x ∘ idx) (S.sheet n).radius
  refine {
    k := S.k n
    large := S.k_large n
    d := d
    depth := depth
    p := 4*s.p
    pos := mul_pos (by decide) s.pos
    W := (4:ℤ) • s.W
    pivot := fun j => by simp [s.pivot]
    offdiag := fun h => by simp [s.offdiag h]
    p_size := by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.bound) (by norm_num)) size
    W_size := fun i j => by
      apply le_trans _ size
      rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr
      simpa using (Nat.cast_le (α := ℝ)).mpr (s.height i j)
    μ := μ
    approved := approved
    event := fun u => packet s d ((4:ℤ) • u)
    mass := fun _ => mass _
    center := by rw [smul_zero]; exact one_mem_packet s d
    fixes := fun {u σ} h => by
      have q := h.2.2 none
      rw [s.period cball, s.period h.1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Int.cast_mul, Int.cast_ofNat] at q
      exact fixed hd σ _ q
    sample := fun a => S.w n (x ∘ idx) (ℓ a)
    moves := by
      rw [← slot _ (.inl ⟨i₀, rfl⟩)]
      obtain ⟨j,hj⟩ := hit
      rw [← hj]
      exact congrFun ((S.sheet n).base _ cball) j
    height := fun a _ => height (ℓ a)
    close := fun h a ha => by
      rw [h.2.1, ← slot a ha]
      refine (dist_le_pi_dist ..).trans (((S.sheet n).close _ h.1).trans ?_)
      gcongr
    rel := fun i => by
      push_cast
      rw [← Function.comp_apply (f := ℓ), mul_assoc, s.algebraic cball i, Finset.mul_sum]
      simp [mul_assoc]
    L := fun σ => s.L (σ ∘ x ∘ idx)
    period := fun h => s.period h.1
    exp := fun h i => by rw [s.exponential h.1, h.2.1]; rfl
    L_close := fun h i => by
      rw [← slot _ (.inr ⟨i, rfl⟩)]
      apply (s.close h.1 i).trans
      gcongr
      linarith
    linear := fun h i => by
      push_cast
      rw [mul_assoc, s.logs h.1, Finset.mul_sum]
      simp [mul_assoc]
    shoot := fun h i => by
      rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul]
      exact h.2.2 i
  }

private theorem produce_day (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx)
    {n R d : ℕ} (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R)
    (μ : Law) (approved : good μ)
    (mass : ∀ u, (S.k n : ℝ)^(2*η-1) ≤ μ.mass (packet s d u))
    (height : ∀ i, μ.h (S.w n (x ∘ idx) i) ≤ (S.k n : ℝ)^c)
    (size : 4 * (R : ℝ) ≤ (S.k n : ℝ)^c)
    (depth : (S.k n : ℝ)^η ≤ 2^d ∧ 2^d ≤ (S.k n : ℝ)^(2*η))
    (hd : 2 ≤ d) (margin : 2*η ≤ S.ξ) :
    ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n ∧
      (∀ a, P.sample a = S.w n (x ∘ idx) (ℓ a)) ∧
      FromOrbit S ℓ n P ∧ P.p = 4*s.p ∧ P.W = (4:ℤ) • s.W := by
  exact ⟨build_day (good:=good) (y:=y) (z:=z) (i₀:=i₀) (η:=η) (c:=c)
    S ℓ slot hit s μ approved mass height size depth hd margin,
    rfl, (fun _ => rfl), ⟨R, s, rfl, rfl, HEq.rfl, rfl, HEq.rfl⟩, rfl, rfl⟩

private lemma find_depth (k : ℝ) (η : ℝ) (hk : 0 < k) (ha : 2 ≤ k^η) :
    ∃ d : ℕ, 2 ≤ d ∧ k^η ≤ 2^d ∧ 2^d ≤ k^(2*η) := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near (one_le_two.trans ha) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1, ?_, hhi.le, ?_⟩
  · cases n with
    | succ _ => omega
    | zero => simpa using (not_lt_of_ge ha) (by simpa using hhi)
  · rw [pow_succ, two_mul, Real.rpow_add hk]
    exact mul_le_mul hlo ha (by norm_num) (by positivity)

private lemma packet_margin {C d : ℕ} {k H ξ : ℝ}
    (hk : 1 ≤ k) (hp : 0 < H)
    (hm : 3*η + 2*η*C ≤ ξ)
    (hs : (2*H)^C ≤ k^η) (hd : 2^d ≤ k^(2*η)) :
    k^(2*η-1) ≤ k^(-(1-ξ)) / (2*H*2^d)^C := by
  have hk' := one_pos.trans_le hk
  rw [le_div_iff₀ (by positivity), mul_pow (2*H)]
  calc
    _ ≤ k^(2*η-1) * (k^η * (k^(2*η))^C) := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hk'.le, ← Real.rpow_add hk', ← Real.rpow_add hk']
      apply Real.rpow_le_rpow_of_exponent_le hk
      linarith

private lemma cheap (S : Family x idx) (C : ℕ) (u : ℝ) (hc : 0 < c) :
    ∀ᶠ n in atTop, u * (2 * (S.H n : ℝ))^C ≤ (S.k n : ℝ)^c := by
  let a := c / (C + 1)
  have ha : 0 < a := by unfold a; positivity
  have eq : a + a*C = c := by unfold a; field_simp; ring
  filter_upwards [S.subpower a ha,
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop (u * 2^C))] with n h h'
  have hp : (0:ℝ) < S.k n := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide) (S.k_large n))
  rw [mul_pow, ← mul_assoc, ← eq, Real.rpow_add hp, Real.rpow_mul_natCast hp.le]
  exact mul_le_mul h' (pow_le_pow_left₀ (by positivity) h C) (by positivity) (by positivity)

variable [Fintype ι]

private lemma choose_margin (C : ℕ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, 3*η + 2*η*C ≤ ξ ∧ 2*η ≤ ξ := by
  let η := ξ / (3 + 2*C)
  have := hξ.1
  have p : 0 < η := by unfold η; positivity
  have eq : η * (3 + 2*C) = ξ := div_mul_cancel₀ _ (by positivity)
  have : 0 ≤ η * C := by positivity
  exact ⟨η, ⟨p, by linarith [hξ.2]⟩, by linarith, by linarith⟩

private theorem marked_days [PacketBound]
    (hg : Adjustable good)
    (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ (c : ℝ), 0 < c → ∀ᶠ n in atTop,
      ∀ (R : ℕ) (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R),
        4 * (R : ℝ) ≤ (S.k n : ℝ)^c →
        ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n ∧
          (∀ a, P.sample a = S.w n (x ∘ idx) (ℓ a)) ∧
          FromOrbit S ℓ n P ∧ P.p = 4*s.p ∧ P.W = (4:ℤ) • s.W := by
  obtain ⟨C, -, serve⟩ := PacketBound.has hg S (ℓ ∘ z) (ℓ ∘ y)
  obtain ⟨η, hη, hm, margin⟩ := choose_margin C S.hξ
  refine ⟨η, hη, fun c hc => ?_⟩
  filter_upwards [cheap S C 1 hη.1, cheap S C 1 hc,
    ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop 2)] with n h₁ h₂ high R s size
  rw [one_mul] at h₁ h₂
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have hH : (0:ℝ) < S.H n := by exact_mod_cast (show 0 < S.H n from S.hH n)
  obtain ⟨d, hd, depth⟩ := find_depth _ η (one_pos.trans_le hk) high
  obtain ⟨μ, approve, ht, mass⟩ := serve n s d
  exact produce_day S ℓ slot hit s μ approve
    (fun u => (packet_margin hk hH hm h₁ depth.2).trans (mass u))
    (fun i => (ht i).trans h₂) size depth hd margin

/-- One margin works on the given family before any orbit is supplied.
At a late scale the packet uses the prescribed pivot set and the prescribed
rational plane. Both integral coordinates acquire the same factor four. -/
public theorem all_days [PacketBound]
    (hg : Adjustable good)
    (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ (c : ℝ), 0 < c → ∀ᶠ n in atTop,
      ∀ (R : ℕ) (s : SheetOrbit S (ℓ ∘ z) (ℓ ∘ y) n R),
        4 * (R : ℝ) ≤ (S.k n : ℝ)^c →
        ∃ P : ScalePacket good y z i₀ s.J η c, P.k = S.k n ∧
          (∀ a, P.sample a = S.w n (x ∘ idx) (ℓ a)) ∧
          P.p = 4*s.p ∧ P.W = (4:ℤ) • s.W := by
  obtain ⟨η, hη, serve⟩ := marked_days (y:=y) (z:=z) (i₀:=i₀) hg S ℓ slot hit
  refine ⟨η, hη, fun c hc => ?_⟩
  filter_upwards [serve c hc] with n ready R s size
  obtain ⟨P, eq, samp, _, plane⟩ := ready R s size
  exact ⟨P, eq, samp, plane⟩

private theorem many_days [SheetOrbits] [PacketBound]
    (adv : Counterexample y z K.val.toRingHom)
    (hg : Adjustable good)
    (S : Family x idx) (ℓ : K → t)
    (slot : ∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ))
    (hit : ℓ (y i₀) ∈ Set.range idx) :
    ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ (c : ℝ), 0 < c → ∀ N : ℕ,
      ∃ (J : Finset ι) (P : ScalePacket good y z i₀ J η c), N ≤ P.k ∧
        ∃ n, N ≤ n ∧ P.k = S.k n ∧ (∀ a, P.sample a = S.w n (x ∘ idx) (ℓ a)) ∧ FromOrbit S ℓ n P := by
  obtain ⟨A, ha⟩ := SheetOrbits.has S (ℓ ∘ z) (ℓ ∘ y)
    ((slot _ (.inr ⟨none, rfl⟩)).trans adv.tau) (by
      intro i
      rw [Function.comp_apply, Function.comp_apply, slot _ (.inr ⟨i,rfl⟩),
          slot _ (.inl ⟨i,rfl⟩)]
      exact adv.exp i)
  obtain ⟨η, hη, serve⟩ := marked_days (y:=y) (z:=z) (i₀:=i₀) hg S ℓ slot hit
  refine ⟨η, hη, fun c hc N => ?_⟩
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [eventually_ge_atTop N, ha, cheap S A 4 hc, serve c hc,
    S.scales.eventually (eventually_ge_atTop N)] with n hn hs size ready large
  obtain ⟨s⟩ := hs
  obtain ⟨P, eq, samp, orbit, _⟩ := ready _ s (by push_cast; exact size)
  exact ⟨_, P, eq.symm ▸ large, n, hn, eq, samp, orbit⟩

end

@[expose] public section

/-- Run of Days, with a constant set of pivots. -/
structure PacketSequence (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι) where
  J : Finset ι
  η : ℝ
  margin : η ∈ Set.Ioo (0:ℝ) 1
  c : ℕ → ℝ
  cheap : Tendsto c atTop (nhds 0)
  day (n : ℕ) : ScalePacket good y z i₀ J η (c n)
  grows (n : ℕ) : n ≤ (day n).k

end

/-- At precision 1/(N+1) one packet with k ≥ N suffices.
The pivots may change, and the packet need not carry a chart or an orbit. -/
@[expose] public def Sparse (good : Law → Prop) (y z : Option ι → K) (i₀ : Option ι) : Prop :=
  ∃ η ∈ Set.Ioo (0:ℝ) 1, ∀ N : ℕ, ∃ (J : Finset ι)
    (P : ScalePacket good y z i₀ J η (1 / ((N:ℝ) + 1))), N ≤ P.k

/-- Pigeonhole on pivot sets is the only selection after obtaining sparse packets. -/
public theorem Sparse.sequence [Fintype ι] {good : Law → Prop} {y z : Option ι → K}
    {i₀ : Option ι} (h : Sparse good y z i₀) : Nonempty (PacketSequence good y z i₀) := by
  classical
  obtain ⟨η,hη,run⟩ := h
  let e (r : ℕ) := 1 / ((r : ℝ) + 1)
  choose slots witness using run
  obtain ⟨J, inf⟩ := Finite.exists_infinite_fiber slots
  choose g hgJ hg using (Set.infinite_coe_iff.mp inf).exists_gt
  have exists_day (n : ℕ) : ∃ P : ScalePacket good y z i₀ J η (e (g n)), n ≤ P.k := by
    rw [← (show slots (g n) = J from hgJ n)]
    obtain ⟨P,hP⟩ := witness (g n)
    exact ⟨P,(hg n).le.trans hP⟩
  choose day grows using exists_day
  exact ⟨⟨J, η, hη, e ∘ g,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => (hg n).le) tendsto_id),
    day, grows⟩⟩

/-- Direct diagonal choice. The power margin is fixed first. At precision N
choose one common scale where the orbit, size and height tests all hold.
No identities between charts at different scales are required. -/
public theorem sparse_packets [Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    Sparse good y z i₀ := by
  classical
  let t := Set.range y ∪ Set.range z
  let := ((Set.finite_range y).union (Set.finite_range z)).fintype
  let x : t → ℂ := fun a => (a.val : ℂ)
  let ℓ (a : K) : t := if h : a ∈ t then ⟨a,h⟩ else ⟨_,.inl ⟨i₀,rfl⟩⟩
  have slot : ∀ a ∈ t, x (ℓ a) = (a : ℂ) := by intro a ha; simp [x, ℓ, ha]
  obtain ⟨m, idx, hit, S⟩ := Sheets.has x (ℓ (y i₀)) (by rw [slot _ (.inl ⟨_,rfl⟩)]; exact ht)
  obtain ⟨S⟩ := S
  obtain ⟨A, ha⟩ := SheetOrbits.has S (ℓ ∘ z) (ℓ ∘ y)
    ((slot _ (.inr ⟨none, rfl⟩)).trans adv.tau) (by
      intro i
      rw [Function.comp_apply, Function.comp_apply, slot _ (.inr ⟨i,rfl⟩),
          slot _ (.inl ⟨i,rfl⟩)]
      exact adv.exp i)
  obtain ⟨C, -, serve⟩ := PacketBound.has hg S (ℓ ∘ z) (ℓ ∘ y)
  obtain ⟨η, hη, hm, margin⟩ := choose_margin C S.hξ
  refine ⟨η, hη, fun N => ?_⟩
  let c := 1 / ((N:ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [ha, cheap S A 4 hc, cheap S C 1 hη.1, cheap S C 1 hc,
    ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop 2), S.scales.eventually (eventually_ge_atTop N)]
    with n hs size h₁ h₂ high large
  obtain ⟨s⟩ := hs
  rw [one_mul] at h₁ h₂
  have hk : (1:ℝ) ≤ S.k n := by exact_mod_cast one_le_two.trans (S.k_large n)
  have hH : (0:ℝ) < S.H n := by exact_mod_cast (show 0 < S.H n from S.hH n)
  obtain ⟨d, hd, depth⟩ := find_depth _ η (one_pos.trans_le hk) high
  obtain ⟨μ, approve, height, mass⟩ := serve n s d
  let P := build_day (y:=y) (z:=z) (i₀:=i₀) (η:=η) (c:=c) (good:=good)
    S ℓ slot hit s μ approve
    (fun u => (packet_margin hk hH hm h₁ depth.2).trans (mass u))
    (fun i => (height i).trans h₂) (by push_cast; exact size) depth hd margin
  exact ⟨s.J, P, large⟩

/-- Keep the original polynomial-gap family and the chart of each day. -/
public theorem orbit_calendar [Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    ∃ (C : PacketSequence good y z i₀) (t : Type) (_ : Fintype t)
      (x : t → ℂ) (m : ℕ) (idx : Fin m → t) (S : Family x idx) (ℓ : K → t) (v : ℕ → ℕ),
      (∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ)) ∧ ℓ (y i₀) ∈ Set.range idx ∧
      (∀ i, i ≤ v i) ∧ (∀ i, (C.day i).k = S.k (v i)) ∧
      (∀ i a, (C.day i).sample a = S.w (v i) (x ∘ idx) (ℓ a)) ∧
      ∀ i, FromOrbit S ℓ (v i) (C.day i) := by
  classical
  let t := Set.range y ∪ Set.range z
  let := ((Set.finite_range y).union (Set.finite_range z)).fintype
  let x : t → ℂ := fun a => (a.val : ℂ)
  let ℓ (a : K) : t := if h : a ∈ t then ⟨a,h⟩ else ⟨_,.inl ⟨i₀,rfl⟩⟩
  have slot : ∀ a ∈ t, x (ℓ a) = (a : ℂ) := by intro a ha; simp [x, ℓ, ha]
  obtain ⟨m, idx, hit, S⟩ := Sheets.has x (ℓ (y i₀)) (by rw [slot _ (.inl ⟨_,rfl⟩)]; exact ht)
  obtain ⟨S⟩ := S
  obtain ⟨η, hη, run⟩ := many_days adv hg S ℓ slot hit
  let e (r : ℕ) := 1 / ((r : ℝ) + 1)
  choose slots witness using fun r => run (e r) (by unfold e; positivity) r
  obtain ⟨J, inf⟩ := Finite.exists_infinite_fiber slots
  choose g hgJ hg using (Set.infinite_coe_iff.mp inf).exists_gt
  have exists_day (n : ℕ) : ∃ P : ScalePacket good y z i₀ J η (e (g n)), n ≤ P.k ∧
      ∃ i, n ≤ i ∧ P.k = S.k i ∧ (∀ a, P.sample a = S.w i (x ∘ idx) (ℓ a)) ∧ FromOrbit S ℓ i P := by
    rw [← (show slots (g n) = J from hgJ n)]
    obtain ⟨P,hP,i,hi,k,samp⟩ := witness (g n)
    exact ⟨P,(hg n).le.trans hP,i,(hg n).le.trans hi,k,samp⟩
  choose day grows w using exists_day
  choose v hv hk hw using w
  exact ⟨⟨J, η, hη, e ∘ g,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_atTop_mono (fun n => (hg n).le) tendsto_id),
    day, grows⟩, t, inferInstance, x, m, idx, S, ℓ, v, slot, hit, hv, hk, (fun i => (hw i).1), fun i => (hw i).2⟩

public theorem chart_calendar [Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    ∃ (C : PacketSequence good y z i₀) (t : Type) (_ : Fintype t)
      (x : t → ℂ) (m : ℕ) (idx : Fin m → t) (S : Family x idx) (ℓ : K → t) (v : ℕ → ℕ),
      (∀ a ∈ Set.range y ∪ Set.range z, x (ℓ a) = (a : ℂ)) ∧ ℓ (y i₀) ∈ Set.range idx ∧
      (∀ i, i ≤ v i) ∧ (∀ i, (C.day i).k = S.k (v i)) ∧
      ∀ i a, (C.day i).sample a = S.w (v i) (x ∘ idx) (ℓ a) := by
  obtain ⟨C,t,fi,x,m,idx,S,ℓ,v,slot,hit,hv,hk,hw,_⟩ := orbit_calendar hg adv i₀ ht
  exact ⟨C,t,fi,x,m,idx,S,ℓ,v,slot,hit,hv,hk,hw⟩

public theorem calendar [Sheets] [SheetOrbits] [PacketBound] {good : Law → Prop} (hg : Adjustable good)
    [Fintype ι] {y z : Option ι → K} (adv : Counterexample y z K.val.toRingHom)
    (i₀ : Option ι) (ht : Transcendental ℚ (y i₀ : ℂ)) :
    Nonempty (PacketSequence good y z i₀) := by
  obtain ⟨C, _⟩ := chart_calendar hg adv i₀ ht
  exact ⟨C⟩

end OAI.NumberTheory.Transcendence.Schanuel.Approximation

#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.Sparse
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.Sparse.sequence
#print axioms OAI.NumberTheory.Transcendence.Schanuel.Approximation.sparse_packets
