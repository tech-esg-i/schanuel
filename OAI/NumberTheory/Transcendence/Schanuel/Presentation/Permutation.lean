module

-- MathDB adaptation. The mathematical lemmas are retained without the upstream proof automation.

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

/-!
# Permutation gates

For a circuit consisting of `MatrixIso.perm` gates, composite action is also
a permutation gate. We can reduce gate equality on such circuits to
elementwise agreement on labels. The proofs below justify each
composition in the explicit permutation certificates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Circuit

namespace MatrixIso

variable {ι : Type} {w : ThermalScale ι} {A B C D : ThermalReg w}

lemma perm_idG :
    (idG : A ⇝ A) = perm (fun _ => Equiv.refl _) :=
  ext (funext (fun _ => Equiv.pmat_refl.symm))

lemma perm_seq (e : ∀ i, A i ≃ B i) (f : ∀ i, B i ≃ C i) :
    (perm e ⨟ (perm f : B ⇝ C) : A ⇝ C) =
      perm (fun i => (e i).trans (f i)) :=
  ext (funext fun i => (Equiv.pmat_trans (e i) (f i)).symm)

lemma perm_par (e : ∀ i, A i ≃ C i) (f : ∀ i, B i ≃ D i) :
    (perm e ⨷ perm f : A ◇ B ⇝ C ◇ D) =
      perm (fun i => (e i).prodCongr (f i)) :=
  ext (funext fun i => (Equiv.pmat_prodCongr (e i) (f i)).symm)

lemma perm_invG (e : ∀ i, A i ≃ B i) :
    (invG (perm e) : B ⇝ A) = perm (fun i => (e i).symm) := rfl

lemma perm_swapG :
    (swapG : A ◇ B ⇝ _) = perm (fun _ => Equiv.prodComm _ _) := rfl

lemma perm_assocG :
    (assocG : (A ◇ B) ◇ C ⇝ _) = perm (fun _ => Equiv.prodAssoc _ _ _) := rfl

lemma perm_leftG :
    (leftG : _ ⇝ A) = perm (fun _ => Equiv.punitProd _) := rfl

lemma perm_rightG :
    (rightG : _ ⇝ A) = perm (fun _ => Equiv.prodPUnit _) := rfl

lemma perm_ext {e f : ∀ i, A i ≃ B i} (h : ∀ i x, e i x = f i x) :
    (perm e : A ⇝ B) = perm f :=
  congrArg _ (funext fun i => Equiv.ext (h i))

namespace PermTrace

-- checker lemmas
lemma leaf (A B : ThermalReg w) (e : ∀ i, A i ≃ B i) : (perm e : A ⇝ B) = perm e := rfl

lemma stepSeq {g : A ⇝ B} {h : B ⇝ C} {e f} (p : g = perm e) (q : h = perm f) :
    g ⨟ h = perm (fun i => (e i).trans (f i)) := by rw [p, q, perm_seq]

lemma stepPar {g : A ⇝ B} {h : C ⇝ D} {e f} (p : g = perm e) (q : h = perm f) :
    g ⨷ h = perm (fun i => (e i).prodCongr (f i)) := by rw [p, q, perm_par]

lemma stepInv {g : A ⇝ B} {e} (p : g = perm e) :
    invG g = perm (fun i => (e i).symm) := by rw [p, perm_invG]

lemma finish {g h : A ⇝ B} {e f} (p : g = perm e) (q : h = perm f)
    (agree : ∀ i x, e i x = f i x) :
    g = h :=
  p.trans ((perm_ext agree).trans q.symm)

end PermTrace

end MatrixIso

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
