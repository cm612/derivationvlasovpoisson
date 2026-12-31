module

public import RieszChaos.ProofsB.Cut.MarkAddPrimitive

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped InnerProductSpace

/-- The exact centred symbol primitive is the field-subtracted primitive
plus the two time-integrated one-mark projections and the double mean. -/
theorem cut_mark_symbol_primitive_eq (α T h : ℝ) (hT : 0 < T) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z w : Phase)
    (hK : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun v : Phase => shellRieszKernel α χ r (x-position v)) (vlasovMeasure f t))
    (haK : ∀ t ∈ profileTimeInterval T, ∀ x : Pos, Integrable (fun v : Phase =>
      ⟪a t v,shellRieszKernel α χ r (x-position v)⟫_ℝ) (vlasovMeasure f t)) :
    let t (u : ℝ) := micClamp T (s+u)
    let p := cut_mark_shell_field α χ r f a
    let e := cut_mark_shell_projection α χ r f a
    let c := cut_mark_shell_constant α χ r f a
    let E (v : Phase) (u : ℝ) := (1-u/h)*e (t u) (Φ (t u) s v)
    let C (u : ℝ) := (1-u/h)*c (t u)
    IntervalIntegrable (fun u => (1-u/h)*p (t u) (Φ (t u) s z) (Φ (t u) s w)) volume 0 h →
    IntervalIntegrable (E z) volume 0 h →
    IntervalIntegrable (E w) volume 0 h →
    IntervalIntegrable C volume 0 h →
    micTriKernel T h (cut_mark_shell α χ r f a) Φ s z w =
      cut_mark_add (micTriKernel T h p Φ s) (fun v => ∫ u in (0:ℝ)..h, E v u)
        (fun v => ∫ u in (0:ℝ)..h, E v u) (∫ u in (0:ℝ)..h, C u) z w := by
  intro t p e c E C hp hz hw hc
  calc
    _ = micTriKernel T h (fun t => cut_mark_add (p t) (e t) (e t) (c t)) Φ s z w := by
      unfold micTriKernel
      congr 1
      funext u
      have ht : t u ∈ profileTimeInterval T := micClamp_mem hT _
      exact congrArg ((1-u/h)*·) (cut_mark_shell_eq α χ r f a (t u) (hK _ ht) (haK _ ht) _ _)
    _ = _ := cut_mark_tri_add T h s Φ p e e c z w hp hz hw hc

/-- The instantaneous subtraction in the drift acts on the same
one-mark terms as the averaged part. -/
theorem cut_mark_tri_drift_add (T h s : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (p : ℝ → Phase → Phase → ℝ) (a b : ℝ → Phase → ℝ) (c : ℝ → ℝ)
    (z w : Phase) :
    let t (u : ℝ) := micClamp T (s+u)
    let F (u : ℝ) := p (t u) (Φ (t u) s z) (Φ (t u) s w)
    let A (v : Phase) (u : ℝ) := a (t u) (Φ (t u) s v)
    let B (v : Phase) (u : ℝ) := b (t u) (Φ (t u) s v)
    let C (u : ℝ) := c (t u)
    IntervalIntegrable F volume 0 h →
    IntervalIntegrable (A z) volume 0 h →
    IntervalIntegrable (B w) volume 0 h →
    IntervalIntegrable C volume 0 h →
    micTriDrift T h (fun t => cut_mark_add (p t) (a t) (b t) (c t)) Φ s z w =
      cut_mark_add (micTriDrift T h p Φ s)
        (fun v => h⁻¹*(∫ u in (0:ℝ)..h, A v u)-a s v)
        (fun v => h⁻¹*(∫ u in (0:ℝ)..h, B v u)-b s v)
        (h⁻¹*(∫ u in (0:ℝ)..h, C u)-c s) z w := by
  intro t F A B C hF hA hB hC
  have he : (∫ u in (0:ℝ)..h, F u+A z u+B w u+C u) =
      (∫ u in (0:ℝ)..h, F u)+(∫ u in (0:ℝ)..h, A z u)+
        (∫ u in (0:ℝ)..h, B w u)+(∫ u in (0:ℝ)..h, C u) := by
    calc
      _ = (∫ u in (0:ℝ)..h, F u+A z u+B w u)+(∫ u in (0:ℝ)..h, C u) :=
        intervalIntegral.integral_add ((hF.add hA).add hB) hC
      _ = ((∫ u in (0:ℝ)..h, F u+A z u)+(∫ u in (0:ℝ)..h, B w u))+(∫ u in (0:ℝ)..h, C u) :=
        congrArg (·+(∫ u in (0:ℝ)..h, C u)) (intervalIntegral.integral_add (hF.add hA) hB)
      _ = _ := congrArg (fun v => v+(∫ u in (0:ℝ)..h, B w u)+(∫ u in (0:ℝ)..h, C u))
        (intervalIntegral.integral_add hF hA)
  change h⁻¹*(∫ u in (0:ℝ)..h, F u+A z u+B w u+C u)-(p s z w+a s z+b s w+c s) =
    (h⁻¹*(∫ u in (0:ℝ)..h, F u)-p s z w) +
      (h⁻¹*(∫ u in (0:ℝ)..h, A z u)-a s z) +
      (h⁻¹*(∫ u in (0:ℝ)..h, B w u)-b s w) + (h⁻¹*(∫ u in (0:ℝ)..h, C u)-c s)
  rw [he]
  ring

end RieszChaos.ProofsB
