/- Supplement to the OpenAI library. Projected logarithms and their comparison at the center. See upstream/ORIGIN.md. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Profile

/-! # Transport of the logarithmic coordinates to the pivot plane

The packet identity at its center is exact for L and hence holds for the
original logarithms up to an error smaller than every exponential scale.
Taking polynomial moments preserves this estimate. The pivot projection
commutes with the change of coordinates exactly. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Specialization MovingFlags ArithmeticPlane Filter Flags
variable {I J D : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u : Ultrafilter D} {s k : LogScale u}
local notation "C" => constGerm u (A:=ℂ)
local notation "E" => UltraGerm u ℂ

private def pairs (r : LogScale u) : Subring (E × E) where
  carrier := {x | r.Mild x.1 ∧ r.Mild x.2 ∧ r.Tiny (x.1-x.2)}
  zero_mem' := ⟨r.good_zero,r.good_zero,by simp only [Prod.fst_zero, Prod.snd_zero, sub_self]; exact r.good_zero⟩
  one_mem' := ⟨r.mild_one,r.mild_one,by simp only [Prod.fst_one, Prod.snd_one, sub_self]; exact r.good_zero⟩
  neg_mem' := by
    rintro ⟨x,y⟩ ⟨a,b,c⟩
    refine ⟨a.neg,b.neg,?_⟩
    change r.Tiny (-x - -y)
    rw [neg_sub_neg, ← neg_sub]
    exact c.neg
  add_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ ⟨a,b,c⟩ ⟨f,g,h⟩
    refine ⟨a.add f,b.add g,?_⟩
    change r.Tiny (x+z-(y+w))
    rw [show x+z-(y+w) = x-y+(z-w) by ring]
    exact c.add h
  mul_mem' := by
    rintro ⟨x,y⟩ ⟨z,w⟩ ⟨a,b,c⟩ ⟨f,g,h⟩
    refine ⟨a.mul f,b.mul g,?_⟩
    change r.Tiny (x*z-y*w)
    rw [show x*z-y*w = (x-y)*z+y*(z-w) by ring]
    exact (c.tiny_mul f).add (b.mul_tiny h)

/- A single use of functoriality transfers the error estimate to every degree. -/
omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma near_affine (d : ℕ) {A : Matrix I J E} (ha : s.All .mild A)
    {x y : I → E} (hx : ∀ i, s.Mild (x i)) (err : ∀ i, s.Tiny (x i - y i)) :
    s.All .tiny (affMat d A x - affMat d A y) := by
  let B : Matrix I J (pairs s) := fun i j =>
    ⟨(A i j,A i j),ha i j,ha i j,by simp only [sub_self]; exact s.good_zero⟩
  let z : I → (pairs s) := fun i =>
    ⟨(x i,y i), hx i, by simpa using (hx i).sub (err i).isMild, err i⟩
  let f := (RingHom.fst E E).comp (pairs s).subtype
  let g := (RingHom.snd E E).comp (pairs s).subtype
  intro i j
  have a := (affMat d B z i j).property
  have b : s.Tiny (f (affMat d B z i j) - g (affMat d B z i j)) := a.2.2
  rw [map_affMat_apply,map_affMat_apply] at b
  exact b

/-- Coordinate matrices on the two sides have one common linear part.
Their only discrepancy is the difference of the centers. -/
private lemma compare_frames (b d : ℕ) (w : I → ℂ) (w' : J → ℂ) (Q : Matrix I J E) (a : E) :
    let F := (logFrame b d w).map C
    let G := (logFrame b d w').map C
    let M := a • affMat d Q 0
    F.coor * M - M * G.coor =
      (a * C (tatePeriod^b)) • (affMat d (C tatePeriod • Q) (C ∘ w) -
        affMat d (C tatePeriod • Q) (Q *ᵥ (C ∘ w'))) := by
  intro F G M
  dsimp only [F,G,M]
  rw [Frame.coor_map,Frame.coor_map,logFrame_coor,logFrame_coor]
  simp only [Matrix.map_smulₛₗ C C _ (map_mul C _),map_affMat,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul,Matrix.mul_smul,
    affMat_mul,mulVec_zero,zero_add,add_zero,Matrix.one_mul,Matrix.mul_one,
    smul_smul,smul_sub,mul_comm a]

/-- Off the homogeneous blocks the twist is tiny on the intermediate scale. -/
lemma frame_forward (b d : ℕ) (w : I → ℂ) (w' : J → ℂ)
    (Q : Matrix I J E) (a : E) (hs : s.Mild a) (hq : s.All .mild Q)
    (err : ∀ i, s.Tiny (C (w i) - (Q *ᵥ (C ∘ w')) i))
    (i : Mon I d) (j : Mon J d) (lt : b+j.val.degree < b+i.val.degree) :
    s.Low (Frame.Twist ((logFrame b d w').map C) ((logFrame b d w).map C)
      (a • affMat d Q 0) i j) := by
  let F := (logFrame b d w).map C
  let G := (logFrame b d w').map C
  let M := a • affMat d Q 0
  have h : s.All .tiny (F.coor * M - M * G.coor) := by
    rw [compare_frames]
    have hQ : s.All .mild (C tatePeriod • Q) :=
      fun i j => (s.sub_const tatePeriod).toMild.mul (hq i j)
    have hd := near_affine d hQ (x:=C ∘ w) (y:=Q *ᵥ (C ∘ w'))
      (fun i => (s.sub_const _).toMild) err
    exact fun r l => (hs.mul (s.sub_const _).toMild).mul_tiny (hd r l)
  have g : s.All .mild G.mat := (LogScale.All.constGerm _).toMild
  have e := h.tiny_mul g i j
  have he : M i j = 0 := by
    unfold M; rw [Matrix.smul_apply]
    have z : affMat d Q 0 i j = 0 := by
      by_contra h
      have := degree_eq_of_affMat h
      omega
    rw [z,smul_zero]
  rw [Matrix.sub_mul, Matrix.mul_assoc M, G.coor_mul_mat, Matrix.mul_one,
    Matrix.sub_apply,he,sub_zero] at e
  exact e.toLow

/-- The pivot projection commutes exactly, also after clearing denominators. -/
lemma frame_back (b d : ℕ) (w : I → ℂ) (w' : J → ℂ)
    (Q : Matrix I J E) (a : E) (eq : Q *ᵥ (C ∘ w') = C ∘ w) :
    ((logFrame b d w').map C).Arrow ((logFrame b d w).map C) (a • affMat d Q 0) := by
  have e := compare_frames b d w w' Q a
  dsimp only at e
  rw [eq, sub_self,smul_zero,sub_eq_zero] at e
  unfold Frame.Arrow Frame.Twist
  rw [e, Matrix.mul_assoc, Frame.coor_mul_mat, Matrix.mul_one]
  apply ShiftGE.smul
  intro i j h
  by_contra ne
  have := degree_eq_of_affMat ne
  change -(↑(b+i.val.degree) : ℤ) - -(↑(b+j.val.degree) : ℤ) < 0 at h
  omega

namespace Focus
variable {ι : Type} [Fintype ι] {K : IntermediateField ℚ ℂ}
  {y z : Option ι → K} {U : Ultrafilter ℕ} {P : ApproxData J y z U}
  (t : Focus P u)

def signal (i : Option ι) : E := seqGerm u (fun v => P.L (t.a v) 1 i)

omit [DecidableEq J] in
lemma center_linear :
    P.Q.map t.see *ᵥ (t.signal ∘ P.pivot) = t.signal := by
  funext i
  rw [mulVec,dotProduct]
  let f := fun j v => (P.W (t.a v) i j : ℂ) / (P.p (t.a v) : ℂ) * P.L (t.a v) 1 (P.pivot j)
  have eq (j : J) : P.Q.map t.see i j * (t.signal ∘ P.pivot) j =
      Germ.coeRingHom u.toFilter (f j) := by
    rw [Matrix.map_apply,see_eq,P.Q_eq]; rfl
  simp_rw [eq]
  rw [← map_sum]
  apply Germ.coe_eq.mpr
  refine .of_forall fun v => ?_
  rw [Finset.sum_apply]
  simp only [f, div_mul_eq_mul_div, ← Finset.sum_div, ← P.linear (P.center (t.a v))]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (P.pos _).ne')

omit [DecidableEq J] in
lemma center_near (fit : t.Fits k s) (mid : IntermediateScale k s) (i : Option ι) :
    s.Tiny (C (z i : ℂ) - (P.Q.map t.see *ᵥ (fun j => C (z (P.pivot j) : ℂ))) i) := by
  have e (r : Option ι) : s.Tiny (t.signal r - C (z r : ℂ)) := by
    apply LogScale.Good.stepDn _ mid.upper
    apply LogScale.Good.toLow
    refine t.tiny (x:=fun v => P.L (t.a v) 1 r - (z r : ℂ)) ?_ fit.high
    exact .of_forall fun v => by rw [← dist_eq_norm_sub]; exact P.L_close (P.center _) r
  have a : s.Tiny ((P.Q.map t.see *ᵥ ((t.signal ∘ P.pivot) -
      (fun j => C (z (P.pivot j) : ℂ)))) i) :=
    s.good_sum (fun j _ => (t.mild fit (P.Q i j)).mul_tiny (e (P.pivot j)))
  rw [mulVec_sub,t.center_linear,Pi.sub_apply] at a
  simpa only [sub_sub_sub_cancel_left] using a.sub (e i)

end Focus

end OAI.NumberTheory.Transcendence.Schanuel.JetBound
