module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBaseProfile
public import RieszChaos.ProofsB.TwoLaw.TwoLawMixture
public import RieszChaos.ProofsB.CutTransport.FinC1
public import RieszChaos.ProofsB.CutTransport.FinCSlice
public import RieszChaos.ProofsB.CutTransport.FinA4
public import RieszChaos.ProofsB.CutTransport.FinA5
public import RieszChaos.ProofsB.CutTransport.FinB3
public import RieszChaos.ProofsB.CutTransport.FinCHb
public import RieszChaos.ProofsB.BIIIWrap.FiveField

/-!
# FC part C2: the good-part field per regime, and `fic_cut_transport_at`

`fic_cut_transport_at (D : CutTrial) : cut_transport_at D` has no hypothesis:
the five B-III fields come from `BIIIWrap.cutTransportFive_of_trial`, the sixth
(`m5_m6_good_bound`) from the three regimes of `D.regime`.

Dependencies: the score regime uses the bound `fic_hb_score_gen` (FinCHb, proved).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinC

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly
open RieszChaos.ProofsB.GfsSplit
open RieszChaos.ProofsB.TwoLaw

/-- The zero loss is subpolynomial. -/
theorem fic_subpoly_zero : SubpolyBound (fun _ : ℕ => (0 : ℝ)) :=
  { nonneg := fun _ => le_rfl
    growth := fun η hη => by
      refine ⟨0, le_rfl, ?_⟩
      filter_upwards with N
      simp }

/-- The good-part bound for one `n` (with the zero loss). -/
theorem fic_good_bound_n (D : CutTrial) {n : ℕ} (hn : 2 ≤ n)
    (hexp : predictionA1 D.row + predictionKappa +
      (-predictionA0 D.row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * ((fun _ : ℕ => (0 : ℝ)) N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  rcases D.regime with ⟨hF, hBP, hcase⟩ | ⟨hm, hDa⟩
  · -- base regimes: the law is the fixed profile `D.g`
    have hP : GPack D.α D.T D.g (fun _ : ℕ => D.g) D.g := gpack_of_base D.hα hBP
    have hlaw : ∀ N : ℕ, 1 ≤ N → (fun _ : ℕ => D.g) N = D.F N := fun N _ => (hF N).symm
    have hstar := fic_star D hn hexp hP hlaw
    rcases hcase with ⟨hSP, hA⟩ | ⟨hα2, hUPLDB, A, hA, hDa'⟩
    · -- score regime: `D.a = velocityScore g`, bounded and Lipschitz
      intro η hη
      exact RieszChaos.ProofsB.FinA.fia_good_bound D n (fun _ : ℕ => (0 : ℝ)) D.a
        (RieszChaos.ProofsB.FinA.fia_sd_trial D) (RieszChaos.ProofsB.FinC.fic_hb_score_gen hSP D.a hA) hstar η hη
    · -- symbol regime: polynomial symbol `A`, split into ball and off-ball
      intro η hη
      refine gfs_good_bound_symbol D n (fun _ : ℕ => (0 : ℝ)) fic_subpoly_zero A hA hDa'
        (RieszChaos.ProofsB.FinA.fia_gate D) ?_
        (RieszChaos.ProofsB.GfsSplit.fib_off D hF hBP A hA hDa' n (fun _ : ℕ => (0 : ℝ)))
        (fun δ hδ => RieszChaos.ProofsB.FinA.fia_hInt D n hA δ hδ) η hη
      intro δ hδ η' hη' hb
      exact fic_good_bound_one D n (fun _ : ℕ => (0 : ℝ)) (gfsSlice A δ)
        (RieszChaos.ProofsB.FinA.fia_slice_sd D hA hδ) η' hη' hb hstar
  · -- mixture regime: `D.a N = velocityScore (D.F N)`
    obtain ⟨lawD, hP⟩ := gpack_of_mixture D hm
    have hlaw : ∀ N : ℕ, 1 ≤ N →
        (fun N : ℕ => if N = 0 then D.g else D.F N) N = D.F N := by
      intro N hN
      simp [show N ≠ 0 by omega]
    have hstar := fic_star D hn hexp hP hlaw
    exact RieszChaos.ProofsB.FinA.fia_good_bound_mixture D hm hDa (fun _ : ℕ => (0 : ℝ)) n hstar

/-- The sixth field `m5_m6_good_bound` for every trial (eventually in `n`). -/
theorem fic_good_bound (D : CutTrial) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * ((fun _ : ℕ => (0 : ℝ)) N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  filter_upwards [eventually_ge_atTop 2, fic_hexp_eventually D.row D.hrow] with n hn hexpn
  exact fic_good_bound_n D hn hexpn

/-- The transport estimate `cut_transport_at D` for every `D : CutTrial`,
with no hypothesis. -/
theorem fic_cut_transport_at (D : CutTrial) : cut_transport_at D :=
  cut_transport_at_of_field D (fun _ : ℕ => (0 : ℝ)) fic_subpoly_zero
    { m1_good_meas := (RieszChaos.ProofsB.BIIIWrap.cutTransportFive_of_trial D (fun _ => 0)).m1_good_meas
      m3_integrable_LT :=
        (RieszChaos.ProofsB.BIIIWrap.cutTransportFive_of_trial D (fun _ => 0)).m3_integrable_LT
      m3_intervalIntegrable_LT :=
        (RieszChaos.ProofsB.BIIIWrap.cutTransportFive_of_trial D (fun _ => 0)).m3_intervalIntegrable_LT
      m4_bad_bound :=
        (RieszChaos.ProofsB.BIIIWrap.cutTransportFive_of_trial D (fun _ => 0)).m4_bad_bound
      m5_tail_bound :=
        (RieszChaos.ProofsB.BIIIWrap.cutTransportFive_of_trial D (fun _ => 0)).m5_tail_bound
      m5_m6_good_bound := fic_good_bound D }

end RieszChaos.ProofsB.FinC
