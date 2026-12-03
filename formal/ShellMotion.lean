import MovingCaps
import SoftPair

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace CurvedKP
namespace Motion

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def factors (h : ι → ℝ → ℝ) (p : ι → Ambient m) (x : Ambient m) (i : ι) := h i (inner (p i) x)

def site (g : ℝ → ℝ) (h k : ι → ℝ → ℝ) (p v : ι → Ambient m) (i : ι) (x : Ambient m) :=
  g (‖x‖^2)*inner x (v i)*factors k p x i*∏ j ∈ Finset.univ.erase i, factors h p x j

def pair (g : ℝ → ℝ) (h k : ι → ℝ → ℝ) (p : ι → Ambient m) (i j : ι) (x : Ambient m) :=
  (-g (‖x‖^2))*factors k p x i*factors k p x j*
    ∏ l ∈ (Finset.univ.erase i).erase j, factors h p x l

private theorem radial_integrable (g : ℝ → ℝ) (a : Ambient m → ℝ)
    (cg : Continuous g) (ca : Continuous a) (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0) :
    Integrable (fun x => g (‖x‖^2)*a x) := by
  apply (show Continuous (fun x : Ambient m => g (‖x‖^2)*a x) by fun_prop).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Ambient m) R)
  intro x hx
  have hr : R < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
  simp [cut _ ((sq_lt_sq₀ hR (norm_nonneg x)).2 hr)]

private theorem pair_swap (g : ℝ → ℝ) (h k : ι → ℝ → ℝ) (p : ι → Ambient m) (i j : ι) :
    pair g h k p i j = pair g h k p j i := by
  funext x
  have eq : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := by
    ext z; simp [and_comm]
  simp only [pair,eq]
  ring

/-- First variation in the original coordinates with actual pair integrals. -/
theorem site_flux (p v : ι → Ambient m) (tangent : ∀ i, inner (p i) (v i) = (0:ℝ))
    (h k k₁ : ι → ℝ → ℝ) (dh : ∀ j t, HasDerivAt (h j) (k j t) t)
    (dk : ∀ j t, HasDerivAt (k j) (k₁ j t) t)
    (g g₁ : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0 ∧ g₁ s=0) (i : ι) :
    2*(∫ x, site g₁ h k p v i x) =
      ∑ j ∈ Finset.univ.erase i, inner (p j) (v i)*(∫ x, pair g h k p i j x) := by
  have ch (j : ι) : Continuous (h j) := continuous_iff_continuousAt.mpr fun t => (dh j t).continuousAt
  have ck (j : ι) : Continuous (k j) := continuous_iff_continuousAt.mpr fun t => (dk j t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have integr (j : ι) : Integrable (fun x => inner (p j) (v i)*pair g h k p i j x) := by
    apply Integrable.const_mul
    change Integrable (fun x => pair g h k p i j x)
    simp only [pair,mul_assoc,factors]
    apply radial_integrable (fun s => -g s) _ cg.neg _ R hR (fun s hs => by simp [(cut s hs).1])
    fun_prop (disch := assumption)
  have e := moving_cap_flux i p (v i) (tangent i) (fun _ => 0) h k k₁ dh dk g g₁ dg cg₁ R hR cut
  simp only [sub_zero] at e
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul (inner (p _) (v i))]
  rw [← integral_finset_sum _ (fun j _ => integr j)]
  rw [← integral_neg] at e
  convert e using 1
  · apply integral_congr_ae
    exact ae_of_all _ (fun x => by dsimp [site,factors]; ring)
  · apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [pair,factors,Finset.mul_sum,Finset.sum_neg_distrib.symm,neg_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem ordered_sign (w a : ι → ι → ℝ) (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (symm : ∀ i j, w i j=w j i) (order : ∀ i j, a i j+a j i≤0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, a i j*w i j) ≤ 0 := by
  classical
  let D := fun i j => if i=j then 0 else a i j*w i j
  have erase (i : ι) : (∑ j ∈ Finset.univ.erase i, a i j*w i j) = ∑ j, D i j := by
    rw [← Finset.sum_erase_add Finset.univ (D i) (Finset.mem_univ i)]
    simp only [D,if_pos rfl,add_zero]
    exact Finset.sum_congr rfl (fun j hj => (if_neg (Finset.ne_of_mem_erase hj).symm).symm)
  simp_rw [erase]
  have zero : (∑ i, ∑ j, (D i j+D j i)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i=j
    · subst j; simp [D]
    · simp only [D,if_neg hij,if_neg (Ne.symm hij),← symm i j,← add_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (order i j) (hw i j hij)
  simp only [Finset.sum_add_distrib] at zero
  have swap : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := Finset.sum_comm
  linarith only [zero,swap]


private theorem pair_nonnegative {m : ℕ} (hm : 3 ≤ m) (count : Fintype.card ι ≤ m+1)
    (p : ι → Ambient (m+2)) (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h k : ι → ℝ → ℝ) (cdf : ∀ i s, h i s=(ν i).real (Iic s)) (ck : ∀ i, Continuous (k i))
    (hk : ∀ i s, 0 ≤ k i s) (g : ℝ → ℝ) (cg : Continuous g)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, -g t = 0)
    (left : ∀ t, t ≤ c → -g t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ -g t)
    (supp : ∀ t, t ∉ Ioc l r → -g t = 0) (i j : ι) (hij : i ≠ j) :
    0 ≤ ∫ x, pair g h k p i j x := by
  let s := (Finset.univ.erase i).erase j
  have jmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
  have hc : s.card < m := by
    dsimp [s]
    rw [Finset.card_erase_of_mem jmem,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
    omega
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  have pos := soft_pair_sign hm hc (p i) (p j) (fun a => p (e a).val) (fun a => ν (e a).val)
    (k i) (k j) (ck i) (ck j) (hk i) (hk j) (fun t => -g t) cg.neg l c r hl hr hz left right supp
  have eq (x : Ambient (m+2)) :
      (∏ a, (ν (e a).val).real (Iic (inner (p (e a).val) x))) = ∏ u ∈ s, factors h p x u := by
    simp_rw [← cdf]
    exact (e.prod_comp (fun a : s => h a.val (inner (p a.val) x))).trans (Finset.prod_coe_sort s (factors h p x))
  simp_rw [eq] at pos
  convert pos using 1
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp [pair,factors,s]; ring)

/-- For a moving family of spherical cap weights, pairwise expansion makes
the lifted, twice-differentiated quadratic-shell integral nonincreasing.
The motion and the smoothing laws are explicit. -/
theorem spherical_shell_derivative_nonpos {m : ℕ} (hm : 3 ≤ m) (count : Fintype.card ι ≤ m+1)
    (p v : ι → ℝ → Ambient (m+2)) (dp : ∀ i t, HasDerivAt (p i) (v i t) t)
    (cv : ∀ i, Continuous (v i)) (t : ℝ) (tangent : ∀ i, inner (p i t) (v i t) = (0:ℝ))
    (expands : ∀ i j, inner (p j t) (v i t)+inner (p i t) (v j t) ≤ (0:ℝ))
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h k k₁ : ι → ℝ → ℝ) (cdf : ∀ i s, h i s=(ν i).real (Iic s))
    (dh : ∀ i s, HasDerivAt (h i) (k i s) s) (dk : ∀ i s, HasDerivAt (k i) (k₁ i s) s)
    (hk : ∀ i s, 0 ≤ k i s)
    (g g₁ : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0 ∧ g₁ s=0)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, -g t = 0)
    (left : ∀ t, t ≤ c → -g t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ -g t)
    (supp : ∀ t, t ∉ Ioc l r → -g t = 0) :
    ∃ D : ℝ, D ≤ 0 ∧ HasDerivAt (fun t => ∫ x : Ambient (m+2),
      g₁ (‖x‖^2)*∏ i, h i (inner (p i t) x)) D t := by
  let P := fun i => p i t
  let V := fun i => v i t
  have ch (j : ι) : Continuous (h j) := continuous_iff_continuousAt.mpr fun s => (dh j s).continuousAt
  have ck (j : ι) : Continuous (k j) := continuous_iff_continuousAt.mpr fun s => (dk j s).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt
  have di := moving_cap_derivative p v dp cv (fun _ => 0) h k dh ck g₁ cg₁ R hR
    (fun s hs => (cut s hs).2) t
  simp only [sub_zero] at di
  have integr (i : ι) : Integrable (site g₁ h k P V i) := by
    change Integrable (fun x => site g₁ h k P V i x)
    simp only [site,mul_assoc,factors]
    apply radial_integrable g₁ _ cg₁ _ R hR (fun s hs => (cut s hs).2)
    fun_prop (disch := assumption)
  let D := ∑ i, ∫ x, site g₁ h k P V i x
  refine ⟨D,?_,?_⟩
  · have ps := ordered_sign (fun i j => ∫ x, pair g h k P i j x)
      (fun i j => inner (P j) (V i)) (pair_nonnegative hm count P ν h k cdf ck hk g cg
        l c r hl hr hz left right supp) (fun i j => congrArg (fun F : Ambient (m+2) → ℝ => ∫ x, F x) (pair_swap g h k P i j)) expands
    have id : 2*D = ∑ i, ∑ j ∈ Finset.univ.erase i, inner (P j) (V i)*(∫ x, pair g h k P i j x) := by
      dsimp [D]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => site_flux P V tangent h k k₁ dh dk g g₁ dg cg₁ R hR cut i)
    linarith only [ps,id]
  · convert di using 1
    dsimp only [D]
    rw [← integral_finset_sum _ (fun i _ => integr i)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [site,P,V,factors,real_inner_comm x (v i t)]
    ring

/-- Monotonicity between arbitrary times of the lifted, smoothed spherical intersection. -/
theorem spherical_shell_motion {m : ℕ} (hm : 3 ≤ m) (count : Fintype.card ι ≤ m+1)
    (p v : ι → ℝ → Ambient (m+2)) (dp : ∀ i t, HasDerivAt (p i) (v i t) t)
    (cv : ∀ i, Continuous (v i)) (tangent : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, inner (p i t) (v i t) = (0:ℝ))
    (expands : ∀ t ∈ Icc (0:ℝ) 1, ∀ i j, inner (p j t) (v i t)+inner (p i t) (v j t) ≤ (0:ℝ))
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h k k₁ : ι → ℝ → ℝ) (cdf : ∀ i s, h i s=(ν i).real (Iic s))
    (dh : ∀ i s, HasDerivAt (h i) (k i s) s) (dk : ∀ i s, HasDerivAt (k i) (k₁ i s) s)
    (hk : ∀ i s, 0 ≤ k i s)
    (g g₁ : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0 ∧ g₁ s=0)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, -g t = 0)
    (left : ∀ t, t ≤ c → -g t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ -g t)
    (supp : ∀ t, t ∉ Ioc l r → -g t = 0) :

    AntitoneOn (fun t => ∫ x : Ambient (m+2),
      g₁ (‖x‖^2)*∏ i, h i (inner (p i t) x)) (Icc (0:ℝ) 1) := by
  let L := fun t => ∫ x : Ambient (m+2), g₁ (‖x‖^2)*∏ i, h i (inner (p i t) x)
  have atTime (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ D : ℝ, D ≤ 0 ∧ HasDerivAt L D t :=
    spherical_shell_derivative_nonpos hm count p v dp cv t (tangent t ht) (expands t ht)
      ν h k k₁ cdf dh dk hk g g₁ dg cg₁ R hR cut l c r hl hr hz left right supp
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · intro t ht
    obtain ⟨_,_,h⟩ := atTime t ht
    exact h.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_,_,h⟩ := atTime t (interior_subset ht)
    exact h.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨D,hd,h⟩ := atTime t (interior_subset ht)
    exact h.deriv.symm ▸ hd

#print axioms spherical_shell_motion

#print axioms spherical_shell_derivative_nonpos

#print axioms site_flux
end Motion
end CurvedKP
