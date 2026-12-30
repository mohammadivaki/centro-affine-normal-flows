import CentroAffine.CurveGeometry
import CentroAffine.CurveMotion
import ChristoffelMinkowski.InitialHypersurface

/-! # Joint regularity of the inverse Gauss map from the embedding

The height in a fixed direction has a unique nondegenerate maximum on
the parameter circle. We apply the smooth maximum theorem as in
RadiiFlow.MotionSurface, now with time and the normal angle as parameters.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open UnifiedFlow.Polar (Body)
open CurvatureImageIterations (IsOriginSymmetric)
open GaussFlow.Circle (u tangent)
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Continuation
namespace CentroAffine
open CentroAffine.Geometry (Direction Space support)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- Smooth embeddings in fixed circle labels with the normal velocity (1.1).
Smoothness on the parameter circle is expressed by the radial extension.
No regularity of the inverse Gauss map is assumed. -/
structure EmbeddedMotionOn (p : ℝ) (I : Set ℝ) (K : ℝ → Body 1)
    (X : ℝ → C(Direction,Space)) (ν : ℝ → Direction → Direction) : Prop where
  domain : IsOpen I
  symmetric : ∀ t ∈ I, IsOriginSymmetric (K t).K
  injective : ∀ t ∈ I, Function.Injective (X t)
  immersion : ∀ t ∈ I, Immersed (X t)
  boundary : ∀ t ∈ I, range (X t) = frontier ((K t).K : Set Space)
  smooth : ∀ t ∈ I, ∀ i : Direction,
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => InitialHypersurface.radial (X z.1) z.2) (t,i.val)
  outer : ∀ t ∈ I, ∀ i, (K t).K.IsOuterNormal (X t i) (ν t i).val
  velocity : ∀ t ∈ I, ∀ i, HasDerivAt (fun v => X v i)
    ((-normalSpeed p ⟪X t i,(ν t i).val⟫ ((K t).K.gaussCurvature (ν t i))) •
      (ν t i).val) t

abbrev EmbeddedMotion (p T : ℝ) := EmbeddedMotionOn p (Iio T)

variable {p T t : ℝ} {I : Set ℝ} {K : ℝ → Body 1} {X : ℝ → C(Direction,Space)}
    {ν : ℝ → Direction → Direction}

namespace EmbeddedMotionOn

theorem support_eq (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) (w : Direction) :
    Embedding.support (X t) w = (K t).h w := by
  let _ : Nonempty Direction := ⟨w⟩
  have hm := Embedding.support_max (X t) w
  refine hm.unique ⟨?_,?_⟩
  · have hx : (K t).X w ∈ range (X t) := by
      rw [F.boundary t ht]
      exact (K t).smooth.isC2Plus.gradient_innerSupportFun_mem_frontier w
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,by simp only [hy,Body.X_normal]⟩
  · rintro _ ⟨y,rfl⟩
    exact ConvexBody.inner_le_innerSupportFun _ (F.outer t ht y).mem

theorem contact (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) (i : Direction) :
    Embedding.Contact (X t) (ν t i) i := by
  intro j
  rw [show X t i = (K t).X (ν t i) from
    (K t).smooth.isC2Plus.eq_gradient_innerSupportFun_of_isOuterNormal (F.outer t ht i),
    Body.X_normal]
  exact ConvexBody.inner_le_innerSupportFun _ (F.outer t ht j).mem

theorem strict (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) : StrictInitial (X t) := by
  refine ⟨F.injective t ht,F.immersion t ht,fun i => ⟨_,F.contact ht i⟩,?_⟩
  intro w
  have he : ⇑(Embedding.support (X t)) = (K t).h := funext (F.support_eq ht)
  rw [he]
  obtain ⟨ρ,hρ,_⟩ := (K t).density w
  exact ⟨ρ,hρ⟩

theorem onto (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) :
    Function.Surjective (ν t) := by
  intro w
  let _ : Nonempty Direction := ⟨w⟩
  have ho : Embedding.Outward (X t) (ν t) :=
    ⟨F.contact ht,(F.strict ht).width,fun y => immersed_tangent (F.immersion t ht) (F.contact ht y)⟩
  have hm := Embedding.support_max (X t) w
  obtain ⟨i,hi⟩ := hm.1
  exact ⟨i,ho.unique w i (fun j => (hm.2 (mem_range_self j)).trans_eq hi.symm)⟩

/-- The height as a function of the normal angle and time. -/
theorem smooth_support (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) (x : ℝ) :
    ContDiffAt ℝ ∞ (angular K).uncurry (t,x) := by
  let f := fun (q : ℝ × ℝ) (z : Space) =>
    ⟪InitialHypersurface.radial (X q.1) z,(u q.2).val⟫
  obtain ⟨i,hi⟩ := F.onto ht (u x)
  have hc := F.contact ht i
  rw [hi] at hc
  have h := (F.strict ht).initialHypersurface
  have hn : SmoothMaximum.Nondegenerate (f (t,x)) i := h.nondegenerate hc
  have hm : ContDiffAt ℝ ∞
      (fun q => sSup ((fun z : Direction => f q z.val) '' univ)) (t,x) := by
    refine SmoothMaximum.smooth (f := f) (y := i) ?_ ?_ hn
    · intro z
      have hh := (F.smooth t ht z).comp (f := fun q : (ℝ × ℝ) × Space => (q.1.1,q.2))
        ((t,x),z.val) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
      exact hh.inner ℝ (GaussFlow.Circle.smooth_u.contDiffAt.comp
        (f := fun q : (ℝ × ℝ) × Space => q.1.2) _
        (contDiffAt_snd.comp _ contDiffAt_fst))
    · intro z hz
      simpa only [f,InitialHypersurface.radial_value] using h.strict_maximum hc z hz
  apply hm.congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p := (t,x))).eventually (F.domain.mem_nhds ht)] with q hq
  simp only [f,InitialHypersurface.radial_value]
  exact (F.support_eq hq (u q.2)).symm

/-- Smoothness of the angular support determines the smooth inverse Gauss map. -/
theorem smooth_inverse (F : EmbeddedMotionOn p I K X ν) (ht : t ∈ I) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (K z.1).X (u z.2)) (t,x) := by
  have he : (fun z : ℝ × ℝ => (K z.1).X (u z.2)) =
      fun z => Curve.γ (angular K z.1) z.2 :=
    funext fun _ => (Curve.γ_X _ _).symm
  rw [he]
  have hs := F.smooth_support ht x
  have hn := GaussFlow.Circle.smooth_u
  have hτ := (contDiff_infty_iff_deriv.mp hn).2
  rw [show deriv (fun y => (u y).val) = fun y => (tangent y).val from
    funext fun y => (GaussFlow.Circle.du y).deriv] at hτ
  exact (hs.smul (hn.contDiffAt.comp (f := Prod.snd) (t,x) contDiffAt_snd)).add
    ((smooth_deriv (angular K) t x hs).smul (hτ.contDiffAt.comp
      (f := Prod.snd) (t,x) contDiffAt_snd))

end EmbeddedMotionOn

namespace EmbeddedMotion

theorem motion (F : EmbeddedMotion p T K X ν) :
    CurveMotion p T K (fun t i => X t i) ν :=
  ⟨F.symmetric,fun _ ht => F.smooth_inverse ht,fun _ ht => F.onto ht,F.outer,F.velocity⟩

end EmbeddedMotion
end CentroAffine
