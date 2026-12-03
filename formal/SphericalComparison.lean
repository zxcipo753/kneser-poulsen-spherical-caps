import SphericalPath
import ShellMotion
import GramLimit

noncomputable section
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace CurvedKP
namespace Endpoint

private theorem gram_psd {m n : ℕ} (p : Fin n → E m) :
    Matrix.PosSemidef (fun i j => (inner (p i) (p j):ℝ)) := by
  let M : Matrix (Fin m) (Fin n) ℝ := fun k i => p i k
  have h : (fun i j => (inner (p i) (p j):ℝ)) = M.transpose*M := by
    ext i j
    simp [M,PiLp.inner_apply,Matrix.mul_apply,mul_comm]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self M

/-- An arbitrary expansive pair of spherical endpoint configurations satisfies
the lifted-shell comparison. Both prescribed endpoint Grams may be singular. -/
theorem arbitrary_spherical_shell {m n : ℕ} [NeZero n] (hm : 3 ≤ m) (count : n ≤ m+1)
    (P Q : Config (m+2) (Fin n)) (ord : ∀ i j, gram Q i j ≤ gram P i j)
    (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h k k₁ : Fin n → ℝ → ℝ) (cdf : ∀ i s, h i s=(ν i).real (Iic s))
    (dh : ∀ i s, HasDerivAt (h i) (k i s) s) (dk : ∀ i s, HasDerivAt (k i) (k₁ i s) s)
    (hk : ∀ i s, 0 ≤ k i s)
    (g g₁ : ℝ → ℝ) (dg : ∀ s, HasDerivAt g (g₁ s) s) (cg₁ : Continuous g₁)
    (R : ℝ) (hR : 0 ≤ R) (cut : ∀ s, R^2<s → g s=0 ∧ g₁ s=0)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, -g t = 0)
    (left : ∀ t, t ≤ c → -g t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ -g t)
    (supp : ∀ t, t ∉ Ioc l r → -g t = 0) : profile g₁ h Q ≤ profile g₁ h P := by
  classical
  have hd : n ≤ m+2 := by omega
  let idx := fun i : Fin n => i.castLE hd
  let pad := fun j : Fin (m+2) => if hn : j.val<n then (⟨j.val,hn⟩ : Fin n) else 0
  have unpad (i : Fin n) : pad (idx i) = i := by simp [pad,idx,i.isLt]
  let gramOf := fun (X : Config (m+2) (Fin n)) (i j : Fin (m+2)) => gram X (pad i) (pad j)
  have psd (X : Config (m+2) (Fin n)) : Matrix.PosSemidef (gramOf X) := gram_psd (fun i => (X (pad i):E (m+2)))
  have diag (X : Config (m+2) (Fin n)) (i : Fin (m+2)) : gramOf X i i = 1 := by
    change inner (X (pad i):E (m+2)) (X (pad i):E (m+2)) = (1:ℝ)
    rw [real_inner_self_eq_norm_sq]
    have unit : ‖(X (pad i):E (m+2))‖=1 := by simp
    rw [unit,one_pow]
  let eps := fun a : ℕ => 1/((a:ℝ)+1)
  have he (a : ℕ) : 0 < eps a := by dsimp [eps]; positivity
  have limit : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have motions a := spherical_unit_motion (gramOf P) (gramOf Q) (psd P) (psd Q) (diag P) (diag Q)
    (fun i j => ord (pad i) (pad j)) (he a)
  choose p v dp cv unit tangent gr exp using motions
  let pts (a : ℕ) (t : ℝ) : Config (m+2) (Fin n) := fun i =>
    ⟨p a (idx i) t, by simpa [mem_sphere] using unit a (idx i) t⟩
  have cmp (a : ℕ) : profile g₁ h (pts a 1) ≤ profile g₁ h (pts a 0) :=
    Motion.spherical_shell_motion hm (by simpa using count)
      (fun i => p a (idx i)) (fun i => v a (idx i)) (fun i => dp a (idx i)) (fun i => cv a (idx i))
      (fun t _ i => tangent a (idx i) t) (fun t ht i j => exp a t ht (idx i) (idx j))
      ν h k k₁ cdf dh dk hk g g₁ dg cg₁ R hR cut l c r hl hr hz left right supp
      (show (0:ℝ) ∈ Icc 0 1 by simp) (show (1:ℝ) ∈ Icc 0 1 by simp) zero_le_one
  have entry (a : ℕ) (t : ℝ) (i j : Fin n) :
      gram (pts a t) i j = ((1-motionTime t)*gram P i j+motionTime t*gram Q i j+
      if idx i=idx j then eps a else 0)/(1+eps a) := by
    simpa only [gramOf,unpad] using gr a (idx i) (idx j) t
  have atEnd (t : ℝ) (X : Config (m+2) (Fin n))
      (ends : ∀ i j, (1-motionTime t)*gram P i j+motionTime t*gram Q i j=gram X i j) :
      Tendsto (fun a => gram (pts a t)) atTop (𝓝 (gram X)) := by
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    simp_rw [entry,ends]
    have hc : ContinuousAt (fun z : ℝ => (gram X i j+if idx i=idx j then z else 0)/(1+z)) 0 := by
      by_cases e : idx i=idx j <;> simp only [e,if_true,if_false] <;> fun_prop (disch := norm_num)
    simpa only [Function.comp_def,ite_self,add_zero,div_one] using hc.tendsto.comp limit
  have integ : Integrable (fun x : E (m+2) => g₁ (‖x‖^2)) := by
    apply (show Continuous (fun x : E (m+2) => g₁ (‖x‖^2)) by fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0:E (m+2)) R)
    intro x hx
    have hn : R < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
    exact (cut _ ((sq_lt_sq₀ hR (norm_nonneg x)).2 hn)).2
  obtain ⟨J,cJ,rep⟩ := shell_gram_continuous (m:=m+2) g₁ cg₁ integ h
    (fun i => continuous_iff_continuousAt.mpr (fun t => (dh i t).continuousAt)) (by
      intro i t
      rw [cdf,abs_of_nonneg measureReal_nonneg]
      simpa using measureReal_mono (μ:=ν i) (subset_univ (Iic t)))
  have transfer (t : ℝ) (X : Config (m+2) (Fin n))
      (hg : Tendsto (fun a => gram (pts a t)) atTop (𝓝 (gram X))) :
      Tendsto (fun a => profile g₁ h (pts a t)) atTop (𝓝 (profile g₁ h X)) := by
    let lift := fun Z : Config (m+2) (Fin n) => (⟨gram Z,Z,rfl⟩ : range (gram (m:=m+2) (ι:=Fin n)))
    have hg' : Tendsto (fun a => lift (pts a t)) atTop (𝓝 (lift X)) := tendsto_subtype_rng.mpr hg
    simpa only [Function.comp_def,lift,rep] using cJ.continuousAt.tendsto.comp hg'
  exact le_of_tendsto_of_tendsto' (transfer 1 Q (atEnd 1 Q (by simp [motionTime])))
    (transfer 0 P (atEnd 0 P (by simp [motionTime]))) cmp

#print axioms arbitrary_spherical_shell
end Endpoint
end CurvedKP
