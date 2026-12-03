import SphericalComparison
import LiftFour
import SlicedShell

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace CurvedKP.Endpoint

private def reindex (b : ℕ) : LiftFour.Lift b ≃ₗᵢ[ℝ] E (b+4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv

private def extendPoint {b : ℕ} (x : E b) : E (b+4) := reindex b (LiftFour.flat x)

private theorem flat_norm {b : ℕ} (x : E b) : ‖extendPoint x‖ = ‖x‖ := by
  rw [extendPoint,(reindex b).norm_map]
  have h := LiftFour.split_dist_sq (LiftFour.flat x) (0 : LiftFour.Lift b)
  have split0 : LiftFour.splitFour (0 : LiftFour.Lift b)=(0,0) := rfl
  simp only [LiftFour.flat,MeasurableEquiv.apply_symm_apply,split0,dist_zero_right,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def liftConfig {b : ℕ} {ι : Type*} (P : Config b ι) : Config (b+4) ι :=
  fun i => ⟨extendPoint (P i),by rw [mem_sphere,dist_zero_right,flat_norm]; simp⟩

private theorem inner_split {b : ℕ} (p : E b) (x : E b × E 4) :
    inner (LiftFour.flat p) (LiftFour.splitFour.symm x) = (inner p x.1:ℝ) := by
  change (∑ a : Fin b ⊕ Fin 4, _) = _
  rw [Fintype.sum_sum_type,PiLp.inner_apply]
  have left (j : Fin b) :
      (inner ((LiftFour.flat p) (Sum.inl j)) ((LiftFour.splitFour.symm x) (Sum.inl j)):ℝ) = inner (p j) (x.1 j) := rfl
  have right (j : Fin 4) :
      (inner ((LiftFour.flat p) (Sum.inr j)) ((LiftFour.splitFour.symm x) (Sum.inr j)):ℝ) = 0 := by
    change (inner (0:ℝ) _ : ℝ) = 0
    simp
  simp only [left,right,Finset.sum_const_zero,add_zero]

private theorem gram_lift {b : ℕ} {ι : Type*} (P : Config b ι) (i j : ι) :
    gram (liftConfig P) i j = gram P i j := by
  change inner (reindex b _) (reindex b _) = (inner _ _:ℝ)
  rw [(reindex b).inner_map_map]
  exact inner_split _ ((P j:E b),0)

private theorem flat_profile {b : ℕ} {ι : Type*} [Fintype ι]
    (P : Config b ι) (h : ι → ℝ → ℝ) (ch : ∀ i, Continuous (h i))
    (η g g₁ : ℝ → ℝ) (dη : ∀ s, HasDerivAt η (g s) s) (dg : ∀ s, HasDerivAt g (g₁ s) s)
    (cg₁ : Continuous g₁) (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2 ≤ s → η s=0 ∧ g s=0 ∧ g₁ s=0) :
    profile g₁ h (liftConfig P) = Real.pi^2 * profile η h P := by
  let split : E b × E 4 ≃ᵐ E (b+4) := LiftFour.splitFour.symm.trans (reindex b).toMeasurableEquiv
  have hs : MeasurePreserving split := (reindex b).measurePreserving.comp LiftFour.splitFour_preserves.symm
  let F := fun x : E (b+4) => g₁ (‖x‖^2)*∏ i, h i (inner (extendPoint (P i)) x)
  have ns (x : E b × E 4) : ‖split x‖^2 = ‖x.1‖^2+‖x.2‖^2 := by
    change ‖reindex b (LiftFour.splitFour.symm x)‖^2 = _
    rw [(reindex b).norm_map]
    have h' := LiftFour.split_dist_sq (LiftFour.splitFour.symm x) (0 : LiftFour.Lift b)
    have split0 : LiftFour.splitFour (0 : LiftFour.Lift b)=(0,0) := rfl
    simpa only [MeasurableEquiv.apply_symm_apply,split0,dist_zero_right] using h'
  have ips (x : E b × E 4) (i : ι) :
      inner (extendPoint (P i)) (split x) = (inner (P i:E b) x.1:ℝ) := by
    change inner (reindex b _) (reindex b _) = _
    rw [(reindex b).inner_map_map]
    exact inner_split _ _
  have eq (x : E b × E 4) :
      F (split x) = (∏ i, h i (inner (P i:E b) x.1))*g₁ (‖x.1‖^2+‖x.2‖^2) := by
    change g₁ (‖split x‖^2)*(∏ i, h i (inner (extendPoint (P i)) (split x))) = _
    rw [ns]
    simp_rw [ips x]
    exact mul_comm _ _
  have cf : Continuous F := by dsimp [F]; fun_prop (disch := assumption)
  have integr : Integrable F := by
    apply cf.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E (b+4)) R)
    intro x hx
    have hr : R < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
    simp [F,(cut _ ((sq_le_sq₀ hR (norm_nonneg x)).2 hr.le)).2.2]
  have iprod := (hs.integrable_comp_emb split.measurableEmbedding).mpr integr
  change Integrable (fun x => F (split x)) at iprod
  simp_rw [eq] at iprod
  change (∫ x, F x) = _
  rw [← hs.integral_comp' F]
  simp_rw [eq]
  change (∫ x : E b × E 4, (∏ i, h i (inner (P i:E b) x.1))*g₁ (‖x.1‖^2+‖x.2‖^2) ∂volume.prod volume) = _
  have descent := weighted_normal_descent (X:=E b) volume (fun x : E b => ‖x‖^2)
    (fun x : E b => ∏ i, h i (inner (P i:E b) x)) η g g₁ (R^2) dη dg cg₁ cut iprod
  dsimp only at descent
  rw [descent]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun _ => mul_comm _ _)

/-- Comparison after descending all four dimensions, for arbitrary spherical
endpoints, with explicit radial shell test and explicitly distributed cap weights. -/
theorem spherical_radial_comparison {b n : ℕ} [NeZero n] (hb : 2≤b) (count : n≤b+3)
    (P Q : Config b (Fin n)) (ord : ∀ i j, gram Q i j ≤ gram P i j)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h k k₁ : Fin n → ℝ → ℝ) (cdf : ∀ i s, h i s=(ν i).real (Iic s))
    (dh : ∀ i s, HasDerivAt (h i) (k i s) s) (dk : ∀ i s, HasDerivAt (k i) (k₁ i s) s)
    (hk : ∀ i s, 0 ≤ k i s) (η g g₁ : ℝ → ℝ) (dη : ∀ s, HasDerivAt η (g s) s)
    (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2≤s → η s=0 ∧ g s=0 ∧ g₁ s=0)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, -g t = 0)
    (left : ∀ t, t ≤ c → -g t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ -g t)
    (supp : ∀ t, t ∉ Ioc l r → -g t = 0) : profile η h Q ≤ profile η h P := by
  have ch (i : Fin n) : Continuous (h i) := continuous_iff_continuousAt.mpr fun s => (dh i s).continuousAt
  have e := arbitrary_spherical_shell (m:=b+2) (by omega) count (liftConfig P) (liftConfig Q)
    (fun i j => by simpa only [gram_lift] using ord i j) ν h k k₁ cdf dh dk hk g g₁ dg cg₁ R hR
    (fun s hs => (cut s hs.le).2) l c r hl hr hz left right supp
  rw [flat_profile Q h ch η g g₁ dη dg cg₁ R hR cut, flat_profile P h ch η g g₁ dη dg cg₁ R hR cut] at e
  exact le_of_mul_le_mul_left e (sq_pos_of_pos Real.pi_pos)

#print axioms spherical_radial_comparison
end CurvedKP.Endpoint
