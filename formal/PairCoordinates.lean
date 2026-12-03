import SlicedShell
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Set WallSlicing
open scoped RealInnerProductSpace
namespace CurvedKP

private theorem aligned_coordinates {m : ℕ} (p : E (m+1)) :
    ∃ (e : ℝ × E m ≃ᵐ E (m+1)) (a : E (m+1) → ℝ) (n : E (m+1) → E m),
      MeasurePreserving e ∧
      (∀ u y, ‖e (u,y)‖^2 = u^2+‖y‖^2) ∧
      (∀ u y, inner p (e (u,y)) = ‖p‖*u) ∧
      ∀ q u y, inner q (e (u,y)) = a q*u + inner (n q) y := by
  obtain ⟨R,hr⟩ := align_first p
  let e := (split m).symm.trans R.symm.toMeasurableEquiv
  have coords (u : ℝ) (y : E m) :
      (((split m).symm (u,y)) 0, tail ((split m).symm (u,y))) = (u,y) := by
    rw [← split_apply, MeasurableEquiv.apply_symm_apply]
  have head_eq (u : ℝ) (y : E m) : (split m).symm (u,y) 0 = u := congrArg Prod.fst (coords u y)
  have tail_eq (u : ℝ) (y : E m) : tail ((split m).symm (u,y)) = y := congrArg Prod.snd (coords u y)
  have member (q : E (m+1)) (u : ℝ) (y : E m) :
      (inner q (e (u,y)) : ℝ) = inner (R q) ((split m).symm (u,y)) := by
    simpa [e] using (R.inner_map_map q (R.symm ((split m).symm (u,y)))).symm
  refine ⟨e,fun q => R q 0,fun q => tail (R q),
    R.symm.measurePreserving.comp (split_preserving m).symm,?_,?_,?_⟩
  · intro u y
    change ‖R.symm ((split m).symm (u,y))‖^2 = _
    rw [R.symm.norm_map, norm_sq_head_tail, head_eq u y, tail_eq u y]
  · intro u y
    rw [member,hr,EuclideanSpace.inner_single_left,head_eq u y]
    rfl
  · intro q u y
    rw [member,inner_head_tail,head_eq u y,tail_eq u y]

/-- Positivity of an actual spherical ambient pair integral. Both derivative
weights are functions of arbitrary original normals. All remaining cuts are
imposed in the original coordinates. The proof constructs the two rotations. -/
theorem ambient_pair_sign {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (p q : E (m+2)) (n : Fin k → E (m+2)) (b : Fin k → ℝ)
    (g h : ℝ → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (f : ℝ → ℝ) (cf : Continuous f) (l c r : ℝ)
    (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, f t = 0)
    (left : ∀ t, t ≤ c → f t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ f t)
    (supp : ∀ t, t ∉ Ioc l r → f t = 0) :
    0 ≤ ∫ x : E (m+2), g (inner p x)*h (inner q x)*
      ({y | ∀ i, b i ≤ inner (n i) y} : Set (E (m+2))).indicator (fun y => f (‖y‖^2)) x := by
  obtain ⟨e₁,a₁,n₁,he₁,sq₁,hp,d₁⟩ := aligned_coordinates p
  obtain ⟨e₂,a₂,n₂,he₂,sq₂,hq,d₂⟩ := aligned_coordinates (n₁ q)
  let e := (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × E m ≃ᵐ ℝ × (ℝ × E m)) |>.trans
    (((MeasurableEquiv.refl ℝ).prodCongr e₂).trans e₁)
  have he : MeasurePreserving e :=
    (he₁.comp ((MeasurePreserving.id (μ:=volume)).prod he₂)).comp volume_preserving_prodAssoc
  let w := fun u : ℝ × ℝ => g (‖p‖*u.1)*h (a₁ q*u.1+‖n₁ q‖*u.2)
  let F := fun x : E (m+2) => g (inner p x)*h (inner q x)*
      ({y | ∀ i, b i ≤ inner (n i) y} : Set (E (m+2))).indicator (fun y => f (‖y‖^2)) x
  let T := fun u : ℝ × ℝ => u.1^2+u.2^2
  let N := fun i => n₂ (n₁ (n i))
  let B := fun (u : ℝ × ℝ) i => b i-a₁ (n i)*u.1-a₂ (n₁ (n i))*u.2
  let G := fun z : (ℝ × ℝ) × E m => w z.1 *
    ({y | ∀ i, B z.1 i ≤ inner (N i) y} : Set (E m)).indicator (fun y => f (T z.1+‖y‖^2)) z.2
  have eq : ∀ z, F (e z) = G z := by
    rintro ⟨⟨u,v⟩,y⟩
    have member : (∀ i, b i ≤ inner (n i) (e₁ (u,e₂ (v,y)))) ↔
        ∀ i, B (u,v) i ≤ inner (N i) y := by
      simp only [d₁,d₂,B,N]
      constructor <;> intro a i <;> linarith only [a i]
    change g (inner p (e₁ (u,e₂ (v,y))))*h (inner q (e₁ (u,e₂ (v,y))))*
      ({x | ∀ i, b i ≤ inner (n i) x} : Set (E (m+2))).indicator _
      (e₁ (u,e₂ (v,y))) = _
    simp only [G,Set.indicator,w,T,mem_setOf_eq,member]
    rw [hp,d₁,hq,sq₁,sq₂,add_assoc (u^2) (v^2) (‖y‖^2)]
  change 0 ≤ ∫ x, F x
  rw [← he.integral_comp' F]
  simp_rw [eq]
  by_cases hi : Integrable G
  · exact sliced_pair_sign volume hm hk (fun _ => N) B T w
      (fun _ => mul_nonneg (hg _) (hh _)) f cf l c r hl hr hz left right supp hi
  · rw [integral_undef hi]

#print axioms ambient_pair_sign
end CurvedKP
