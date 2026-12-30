import CentroAffine.CurveAngles
import CentroAffine.CurveAffine
import CentroAffine.CurveFrame
import CentroAffine.CurveRegular

/-! # From (1.1) to (3.2)

The angular maps below are smooth lifts of circle diffeomorphisms. Their
inverse is the reverse-time angular map. The reparametrized curves have
the same images as the original embeddings at every time.
-/

noncomputable section
open Real Set
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open GaussFlow.Circle (u)
namespace CentroAffine
open CentroAffine.Geometry (Direction Space)
open CentroAffine.Curve

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type*} {p T t t₀ : ℝ} {K : ℝ → Body 1} {X : ℝ → ι → Space}
    {ν : ℝ → ι → Direction}

/-- The geometric normal velocity agrees with (1.1) at every normal. -/
theorem CurveMotion.velocity_normal (F : CurveMotion p T K X ν) (ht : t < T) (x : ℝ) :
    ⟪factor p (angular K t) x • normal (angular K t) x,(u x).val⟫ =
      -normalSpeed p ((K t).h (u x)) ((K t).K.gaussCurvature (u x)) := by
  rw [normal_component (F.planar ht).oval,normalSpeed_eq]
  rfl

theorem CurveMotion.image (F : CurveMotion p T K X ν) (ht : t < T) :
    range (γ (angular K t)) = range (X t) := by
  have he (i : ι) : X t i = (K t).X (ν t i) :=
    (K t).smooth.isC2Plus.eq_gradient_innerSupportFun_of_isOuterNormal (F.outer t ht i)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := F.onto t ht (u x)
    exact ⟨i,by rw [he i,hi,angular,γ_X]⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := GaussFlow.Circle.surjective (ν t i)
    exact ⟨x,by rw [angular,γ_X,hx,he i]⟩

/-- At any reference time the normal angle labels the curve. Starting with
these labels, the affine parametrization exists on the entire ancient interval. -/
theorem CurveMotion.affine_parametrization (F : CurveMotion p T K X ν) (h₀ : t₀ < T) :
    ∃ Θ Ψ : Family, (∀ x, Θ t₀ x = x) ∧ ∀ t < T,
      (∀ x, ContDiffAt ℝ ∞ Θ.uncurry (t,x)) ∧ ContDiff ℝ ∞ (Ψ t) ∧
      Function.LeftInverse (Ψ t) (Θ t) ∧ Function.RightInverse (Ψ t) (Θ t) ∧
      (∀ x, Θ t (x + 2*π) = Θ t x + 2*π) ∧
      range (fun x => γ (angular K t) (Θ t x)) = range (X t) ∧
      ∀ x, HasDerivAt (fun v => γ (angular K v) (Θ v x))
        (factor p (angular K t) (Θ t x) • normal (angular K t) (Θ t x)) t := by
  let G := F.flow
  refine ⟨angles G t₀,fun t => angles G t t₀,angles_self G h₀,?_⟩
  intro t ht
  have hi : Function.RightInverse (angles G t t₀) (angles G t₀ t) := angles_inverse G ht h₀
  refine ⟨angles_smooth G h₀ ht,?_,angles_inverse G h₀ ht,hi,angles_periodic G h₀ ht,?_,?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact (angles_smooth G ht h₀ x).comp (f := fun y => (t₀,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  · change range (γ (angular K t) ∘ angles G t₀ t) = _
    rw [Set.range_comp,hi.surjective.range_eq, Set.image_univ,F.image ht]
  · intro x
    exact affine_equation G ht (θ := fun v => angles G t₀ v x) (angles_deriv G h₀ ht x)

end CentroAffine
