/- Modified from OpenAI, openai/math. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Measurements
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile
public import OAI.NumberTheory.Transcendence.Schanuel.Flags.Moment
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Bound
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Boundary
public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Diagram
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Length
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.DegreeSum

/-!
# Incompatibility of the jet and moment bounds

The arithmetic packing bound constrains the sum of plane codimensions
at each measured pair of degrees. A separate simplex count exceeds this
budget at a pair chosen using the positive rate from FixedBudget.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open ArithmeticPlane DiskDiagram Filter JetBound PolyAction Kummer MovingFlags MomentPacking

/-- At any admissible reserve choose the width independently of the smaller
height factor. The same choice works for all degrees and jet orders. -/
public theorem choose_width {η β : ℝ} (hp : 0 < η) (lo : 1-η/2 < β) :
    ∃ a : Set.Ioo (0:ℝ) (η/2), 1-a.val < β := by
  obtain ⟨a,h,h'⟩ := exists_between (show max 0 (1-β) < η/2 from
    max_lt (by linarith) (by linarith))
  obtain ⟨h₀,hβ⟩ := max_lt_iff.mp h
  exact ⟨⟨a,h₀,h'⟩, by change 1-a < β; linarith⟩

variable [StateSpace.Facts]

public lemma bandwidth {p : Calibration.Plan} {N : ℕ} {δ : ℝ}
    (s : MeasurementSystem p N δ) : Bandwidth s.venue s.b := by
  obtain ⟨c, h⟩ := fitsBand p s.R
  exact ⟨c, (s.f.eventually h).mono fun _ hi =>
    (inv_mul_le_iff₀' (p.log_K_pos _)).mpr hi⟩

section

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K}
variable {U : Ultrafilter ℕ} {d m : ℕ} {δ : ℝ}

omit [StateSpace.Facts] in
public lemma poised {D : Type} (u : Ultrafilter D) (e : PathDiagram y z d m) :
    JetProfile y z m (m+1) (Variation.still u e.g.G₃ e.g.F₃) := by
  refine ⟨?_, ?_, e.g.F₃, rfl, e.gen.top, e.gen.contain⟩
  · change e.g.G₃.degree = _
    rw [e.gen.frame]
    rfl
  · exact congrArg (Frame.map (constGerm u)) e.gen.frame

/-- A single diagram bounds the sum of the actual plane codimensions
at all orders from zero to m. No geometric lower bound enters here. -/
public theorem plane_budget [DecidableEq J] [Curves.ProGalois] [MomentPacking.PackingBound]
    (P : ApproxData J y z U)
    (a : Set.Ioo (0:ℝ) (P.η/2)) (e : PathDiagram y z d m)
    (s : MeasurementSystem (plan P a d) e.N δ) (hs : s.Prime) : Budget P δ d m := by
  by_contra hex
  let t : Focus P s.f.V := ⟨_, s.f.tendsto⟩
  have fit : t.Fits s.K s.S := by
    refine ⟨fun _ => rfl, .of_forall fun i => ?_⟩
    suffices 1 - P.η ≤ s.w.β from
      Real.rpow_le_rpow_of_exponent_le ((plan P a d).one_lt_K _).le this
    refine le_trans ?_ s.w.lower.le
    change _ ≤ 1 - a.val
    linarith [P.margin.1,a.property.2]
  obtain ⟨σ, mem, late⟩ := e.execute P a s hs
  refine MomentPacking.PackingBound.clash P d s.f.tendsto (.of_forall fun _ => rfl) (bandwidth s)
    s.pp.center σ (fun v => .of_forall (mem v)) (fun v i => (χ (σ v i)) ^ (m+1))
    (fun v => (s.m v).x (Variation.still s.f.V e.g.G₃ e.g.F₃))
    (fun v => (s.m v).band e.r₃.tame) late ?_
  have mn : m+1 ≤ e.N := by have := e.large; omega
  intro v
  have cert := certificateOfExcess P hex t fit (s.m v).midscale mn e.large (poised _ e)
  have get : Certificate s.K s.S e.N δ (Variation.still s.f.V e.g.G₃ e.g.F₃)
      (matrixGerm s.f.V (fun i => momentMap d (P.p (t.a i) : ℤ) (P.W (t.a i))))
      (matrixGerm s.f.V (fun _ => evalColumn (A:=J) d (0 : J → ℤ))) := by
    rw [← momentMap_germ, matrixGerm_const, map_evalColumn]
    exact cert
  have g := Certificate.length_lt (s.m v) get e.r₃.tame
  rw [show t.a = s.venue.k from rfl] at g
  exact g

end

/-- With an adjustable choice of laws and a fixed approximation datum, the
same positive floor controls all degrees and all cutoff orders.
The primed measurements themselves may depend on both indices. -/
public def UniformBudget : Prop :=
  ∃ good : Places.Law → Prop, Places.Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (J : Type) [Fintype J] [DecidableEq J] (K : IntermediateField ℚ ℂ)
      (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
      (∀ n, good (P.μ n)) → ∃ δ : ℝ, 0 < δ ∧ ∀ d m : ℕ, Budget P δ d m

@[expose] public def FixedBudget : Prop :=
  ∃ good : Places.Law → Prop, Places.Adjustable good ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
      (J : Type) [Fintype J] [DecidableEq J] (K : IntermediateField ℚ ℂ)
      (y z : Option ι → K) (U : Ultrafilter ℕ) (P : ApproxData J y z U),
      (∀ n, good (P.μ n)) → ∀ d m : ℕ, Budget P (P.η/4) d m

section
variable [Flags.Generation] [Curves.ProGalois] [MomentPacking.PackingBound]

public theorem from_schedule {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
    {good : Places.Law → Prop} {β δ : ℝ} (P : ApproxData J y z U)
    (hp : ∀ n, good (P.μ n)) (lo : 1 - P.η/2 < β) (sched : Schedule good β δ) :
    ∀ d m : ℕ, Budget P δ d m := by
  obtain ⟨a, ha⟩ := choose_width P.margin.1 lo
  intro d m
  obtain ⟨e⟩ := PathDiagram.available P.adv d m
  obtain ⟨s, hs⟩ := sched (plan P a d) ha hp e.N
  exact plane_budget P a e s hs

/-- The weaker existential hypothesis remains sufficient. -/
public theorem uniform_budget (power : SystemExistence) : UniformBudget := by
  classical
  obtain ⟨good, adj, floor⟩ := power
  refine ⟨good, adj, ?_⟩
  intro ι _ _ J _ _ K y z U P hp
  obtain ⟨β, lo, hi⟩ := exists_between (show 1 - P.η / 2 < 1 by linarith [P.margin.1])
  obtain ⟨δ, pos, sched⟩ := floor β ⟨by linarith [P.margin.2], hi⟩
  exact ⟨δ,pos,from_schedule P hp lo sched⟩

/-- A single violating interior rate would suffice to refute the endpoint.
No measurement at the endpoint or limit of systems is required. -/
public theorem fixed_budget (power : AtRate) : FixedBudget := by
  classical
  obtain ⟨good, adj, rate⟩ := power
  refine ⟨good, adj, ?_⟩
  intro ι _ _ J _ _ K y z U P hp d m
  apply _root_.Schanuel.FiniteBounds.endpoint P.margin.2 (Fintype.card J) d
    (Fintype.card (Mon J d)) (total P d m)
  intro β hβ lo
  exact from_schedule P hp lo (rate β hβ) d m

end

omit [StateSpace.Facts] in
public theorem FixedBudget.uniform (b : FixedBudget) : UniformBudget := by
  obtain ⟨good,adj,upper⟩ := b
  refine ⟨good,adj,?_⟩
  intro ι _ _ J _ _ K y z U P hp
  exact ⟨_,div_pos P.margin.1 (by norm_num), upper ι J K y z U P hp⟩

omit [StateSpace.Facts] in
/-- The geometric contradiction uses just the numerical comparison. -/
public theorem exclude_of_budget (upper : UniformBudget) : ArithmeticPlane.NoApproxData := by
  classical
  obtain ⟨good, adj, bound⟩ := upper
  refine ⟨good, adj, ?_⟩
  intro ι _ J _ K y z U P hp
  obtain ⟨δ, pos, atPair⟩ := bound ι J K y z U P hp
  obtain ⟨d,m,h⟩ := over_budget P pos
  exact h (atPair d m)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
