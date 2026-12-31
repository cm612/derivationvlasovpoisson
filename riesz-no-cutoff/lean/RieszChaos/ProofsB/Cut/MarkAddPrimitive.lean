module

public import RieszChaos.ProofsB.Cut.MarkAddJets
public import RieszChaos.ProofsB.M3.SymProject
public import RieszChaos.ProofsB.MicLagTri

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace

/-- The general-symbol shell source with both marks centred under the
sampling law. The generating characteristic is kept separate. -/
noncomputable def cut_mark_shell (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ) :=
  separatelyCentredKernel (vlasovMeasure f t) (mthree_raw_symbol_shell α χ r (a t))

/-- The symmetrized shell with its field term subtracted from both marks. -/
noncomputable def cut_mark_shell_field (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ) (z w : Phase) :=
  let F (x : Pos) := ∫ v, shellRieszKernel α χ r (x-position v) ∂vlasovMeasure f t
  mthree_raw_symbol_shell α χ r (a t) z w -
    ⟪a t z,F (position z)⟫_ℝ - ⟪a t w,F (position w)⟫_ℝ

/-- The remaining projection of the other mark's symbol. -/
noncomputable def cut_mark_shell_projection (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ) (z : Phase) :=
  ∫ v, ⟪a t v,shellRieszKernel α χ r (position z-position v)⟫_ℝ ∂vlasovMeasure f t

noncomputable def cut_mark_shell_constant (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ) :=
  ∫ z, (∫ v, mthree_raw_symbol_shell α χ r (a t) z v ∂vlasovMeasure f t) ∂vlasovMeasure f t

/-- At a fixed time the separately centred source is the field-subtracted
source plus the two one-mark convolutions and the double mean. -/
theorem cut_mark_shell_eq (α : ℝ) (χ : ℝ → ℝ) (r : ℝ)
    (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos) (t : ℝ)
    (hK : ∀ x : Pos, Integrable (fun w : Phase => shellRieszKernel α χ r (x-position w))
      (vlasovMeasure f t))
    (haK : ∀ x : Pos, Integrable (fun w : Phase =>
      ⟪a t w,shellRieszKernel α χ r (x-position w)⟫_ℝ) (vlasovMeasure f t))
    (z w : Phase) :
    cut_mark_shell α χ r f a t z w =
      cut_mark_add (cut_mark_shell_field α χ r f a t)
        (cut_mark_shell_projection α χ r f a t) (cut_mark_shell_projection α χ r f a t)
        (cut_mark_shell_constant α χ r f a t) z w := by
  let μ := vlasovMeasure f t
  let F (x : Pos) := ∫ v, shellRieszKernel α χ r (x-position v) ∂μ
  let G (z : Phase) := cut_mark_shell_projection α χ r f a t z
  let c := cut_mark_shell_constant α χ r f a t
  have hc : c = ∫ v, ⟪a t v,F (position v)⟫_ℝ - G v ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun v => mthree_symbol_shell_first_mean v (hK (position v)) (haK (position v))
  have he := mthree_symbol_shell_centered_eq μ α χ r (a t) hK haK z w
  change cut_mark_shell α χ r f a t z w =
    mthree_raw_symbol_shell α χ r (a t) z w - (⟪a t z,F (position z)⟫_ℝ-G z) -
      (⟪a t w,F (position w)⟫_ℝ-G w) + (∫ v, ⟪a t v,F (position v)⟫_ℝ - G v ∂μ) at he
  rw [← hc] at he
  rw [he]
  change _ = mthree_raw_symbol_shell α χ r (a t) z w -
    ⟪a t z,F (position z)⟫_ℝ - ⟪a t w,F (position w)⟫_ℝ + G z + G w + c
  ring

/-- Linearity of the finite-window triangular primitive for two one-mark
corrections and a scalar time-dependent term. -/
theorem cut_mark_tri_add (T h s : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (p : ℝ → Phase → Phase → ℝ) (a b : ℝ → Phase → ℝ) (c : ℝ → ℝ)
    (z w : Phase) :
    let t (u : ℝ) := micClamp T (s+u)
    let F (u : ℝ) := (1-u/h)*p (t u) (Φ (t u) s z) (Φ (t u) s w)
    let A (v : Phase) (u : ℝ) := (1-u/h)*a (t u) (Φ (t u) s v)
    let B (v : Phase) (u : ℝ) := (1-u/h)*b (t u) (Φ (t u) s v)
    let C (u : ℝ) := (1-u/h)*c (t u)
    IntervalIntegrable F volume 0 h →
    IntervalIntegrable (A z) volume 0 h →
    IntervalIntegrable (B w) volume 0 h →
    IntervalIntegrable C volume 0 h →
    micTriKernel T h (fun t => cut_mark_add (p t) (a t) (b t) (c t)) Φ s z w =
      cut_mark_add (micTriKernel T h p Φ s) (fun v => ∫ u in (0:ℝ)..h, A v u)
        (fun v => ∫ u in (0:ℝ)..h, B v u) (∫ u in (0:ℝ)..h, C u) z w := by
  intro t F A B C hF hA hB hC
  calc
    _ = ∫ u in (0:ℝ)..h, F u+A z u+B w u+C u := by
      unfold micTriKernel
      congr 1
      funext u
      dsimp only [F,A,B,C,t,cut_mark_add]
      ring
    _ = (∫ u in (0:ℝ)..h, F u+A z u+B w u)+(∫ u in (0:ℝ)..h, C u) :=
      intervalIntegral.integral_add ((hF.add hA).add hB) hC
    _ = ((∫ u in (0:ℝ)..h, F u+A z u)+(∫ u in (0:ℝ)..h, B w u))+(∫ u in (0:ℝ)..h, C u) :=
      congrArg (·+(∫ u in (0:ℝ)..h, C u)) (intervalIntegral.integral_add (hF.add hA) hB)
    _ = _ := congrArg (fun v => v+(∫ u in (0:ℝ)..h, B w u)+(∫ u in (0:ℝ)..h, C u))
      (intervalIntegral.integral_add hF hA)

end RieszChaos.ProofsB
