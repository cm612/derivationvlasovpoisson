module

public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase
public import CoulombCutoff.Infra.Flow.TimeDependent
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools

/-!
# Elementary flow bounds from a linear growth field estimate

For a global time-dependent flow `φ` of a field `F` satisfying
`‖F t z‖ ≤ ‖z‖ + CE`, trajectories grow linearly in the initial point on
every bounded time window.  This is the crude displacement bound used for
the mixture-law decay and for the base-time derivatives of the transported
paths.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB

/-- Linearly growing field trajectories have at most linear growth on a
bounded time window, forward or backward. -/
lemma flow_disp_linear_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {φ : ℝ → ℝ → E → E}
    (hφ : CoulombCutoff.IsTimeDepFlow F φ)
    {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hF : ∀ t z, ‖F t z‖ ≤ ‖z‖ + CE)
    {L : ℝ} (hL0 : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : ℝ, |t - s| ≤ L → ∀ z : E,
      ‖φ t s z‖ ≤ C * (1 + ‖z‖) := by
  let C : ℝ := (1 + CE) * Real.exp L
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, ?_⟩
  intro t s hts z
  have hbound_gron : ∀ {b : ℝ} (hab : 0 ≤ b) (z0 : E)
      (γ : ℝ → E) (γ' : ℝ → E)
      (hcont : ContinuousOn γ (Set.Icc 0 b))
      (hder : ∀ x ∈ Set.Ico (0 : ℝ) b,
        HasDerivWithinAt γ (γ' x) (Set.Ici x) x)
      (hstart : γ 0 = z0)
      (hstep : ∀ x ∈ Set.Ico (0 : ℝ) b, ‖γ' x‖ ≤ ‖γ x‖ + CE),
      ‖γ b‖ ≤ (1 + CE) * Real.exp b * (1 + ‖z0‖) := by
    intro b hb z0 γ γ' hcont hder hstart hstep
    have hstep' : ∀ x ∈ Set.Ico (0 : ℝ) b, ‖γ' x‖ ≤ 1 * ‖γ x‖ + CE := by
      intro x hx
      simpa using hstep x hx
    have key := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := γ) (f' := γ') (δ := ‖z0‖) (K := 1) (ε := CE)
      (a := 0) (b := b) hcont hder (by rw [hstart]) hstep' b ⟨hb, le_rfl⟩
    have hg : gronwallBound ‖z0‖ 1 CE b =
        ‖z0‖ * Real.exp b + CE * (Real.exp b - 1) := by
      simp [gronwallBound]
    rw [sub_zero, hg] at key
    have heb0 : 0 ≤ Real.exp b := (Real.exp_pos b).le
    have h1 : (‖z0‖ + CE) * Real.exp b ≤ (1 + CE) * Real.exp b * (1 + ‖z0‖) := by
      have hz : ‖z0‖ + CE ≤ (1 + CE) * (1 + ‖z0‖) := by
        nlinarith [norm_nonneg z0]
      calc (‖z0‖ + CE) * Real.exp b ≤ ((1 + CE) * (1 + ‖z0‖)) * Real.exp b :=
            mul_le_mul_of_nonneg_right hz heb0
        _ = (1 + CE) * Real.exp b * (1 + ‖z0‖) := by ring
    have h2 : ‖z0‖ * Real.exp b + CE * (Real.exp b - 1) ≤
        (‖z0‖ + CE) * Real.exp b := by
      nlinarith [mul_nonneg hCE0 heb0]
    calc ‖γ b‖ ≤ ‖z0‖ * Real.exp b + CE * (Real.exp b - 1) := key
      _ ≤ (‖z0‖ + CE) * Real.exp b := h2
      _ ≤ (1 + CE) * Real.exp b * (1 + ‖z0‖) := h1
  rcases le_total s t with hst | hts'
  · let b : ℝ := t - s
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hbL : b ≤ L := by
      dsimp [b]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - s)] at hts
      exact hts
    let γ : ℝ → E := fun q => φ (s + q) s z
    let γ' : ℝ → E := fun q => F (s + q) (γ q)
    have hcont : ContinuousOn γ (Set.Icc 0 b) := by
      intro x hx
      have hca : ContinuousAt γ x := by
        have hshift : ContinuousAt (fun q : ℝ => s + q) x :=
          (continuous_const.add continuous_id).continuousAt
        have h0 : ContinuousAt (fun r : ℝ => φ r s z) (s + x) :=
          (hφ.deriv s z (s + x)).continuousAt
        simpa [γ, Function.comp_def] using h0.comp hshift
      exact hca.continuousWithinAt
    have hder : ∀ x ∈ Set.Ico (0 : ℝ) b,
        HasDerivWithinAt γ (γ' x) (Set.Ici x) x := by
      intro x hx
      have hshift : HasDerivAt (fun q : ℝ => s + q) 1 x := by
        simpa [add_comm] using (hasDerivAt_id x).const_add s
      have h0 := hφ.deriv s z (s + x)
      have hcomp := HasDerivAt.scomp x h0 hshift
      simpa [γ, γ', Function.comp_def] using hcomp.hasDerivWithinAt
    have hstart : γ 0 = z := by simp [γ, hφ.self]
    have hstep : ∀ x ∈ Set.Ico (0 : ℝ) b, ‖γ' x‖ ≤ ‖γ x‖ + CE :=
      fun x _ => hF (s + x) (γ x)
    have key := hbound_gron hb0 z γ γ' hcont hder hstart hstep
    have hbe : Real.exp b ≤ Real.exp L := Real.exp_le_exp.mpr hbL
    have hbez : (1 + CE) * Real.exp b * (1 + ‖z‖) ≤
        (1 + CE) * Real.exp L * (1 + ‖z‖) := by
      gcongr
    have heq : γ b = φ t s z := by dsimp [γ, b]; rw [show s + (t - s) = t by ring]
    rw [heq] at key
    exact key.trans (by simpa [C] using hbez)
  · let b : ℝ := s - t
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hbL : b ≤ L := by
      dsimp [b]
      rw [abs_of_nonpos (by linarith : t - s ≤ 0)] at hts
      simpa [neg_sub] using hts
    let γ : ℝ → E := fun q => φ (s - q) s z
    let γ' : ℝ → E := fun q => -F (s - q) (γ q)
    have hcont : ContinuousOn γ (Set.Icc 0 b) := by
      intro x hx
      have hca : ContinuousAt γ x := by
        have hshift : ContinuousAt (fun q : ℝ => s - q) x :=
          (continuous_const.sub continuous_id).continuousAt
        have h0 : ContinuousAt (fun r : ℝ => φ r s z) (s - x) :=
          (hφ.deriv s z (s - x)).continuousAt
        simpa [γ, Function.comp_def] using h0.comp hshift
      exact hca.continuousWithinAt
    have hder : ∀ x ∈ Set.Ico (0 : ℝ) b,
        HasDerivWithinAt γ (γ' x) (Set.Ici x) x := by
      intro x hx
      have hshift : HasDerivAt (fun q : ℝ => s - q) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub s
      have h0 := hφ.deriv s z (s - x)
      have hcomp := HasDerivAt.scomp x h0 hshift
      have hder : HasDerivWithinAt (fun q : ℝ => φ (s - q) s z)
          ((-1 : ℝ) • F (s - x) (φ (s - x) s z)) (Set.Ici x) x :=
        hcomp.hasDerivWithinAt
      simpa [γ, γ', neg_smul, one_smul] using hder
    have hstart : γ 0 = z := by simp [γ, hφ.self]
    have hstep : ∀ x ∈ Set.Ico (0 : ℝ) b, ‖γ' x‖ ≤ ‖γ x‖ + CE := by
      intro x _
      have := hF (s - x) (γ x)
      simpa [γ', norm_neg] using this
    have key := hbound_gron hb0 z γ γ' hcont hder hstart hstep
    have hbe : Real.exp b ≤ Real.exp L := Real.exp_le_exp.mpr hbL
    have hbez : (1 + CE) * Real.exp b * (1 + ‖z‖) ≤
        (1 + CE) * Real.exp L * (1 + ‖z‖) := by
      gcongr
    have heq : γ b = φ t s z := by
      dsimp [γ, b]
      rw [show s - (s - t) = t by ring]
    rw [heq] at key
    exact key.trans (by simpa [C] using hbez)

end RieszChaos.ProofsB.CutBIII
