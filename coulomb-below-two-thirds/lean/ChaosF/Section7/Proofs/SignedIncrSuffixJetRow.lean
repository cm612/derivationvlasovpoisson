module
public import ChaosF.Section7.Proofs.SignedIncrParameterJets
public import ChaosF.Section7.Proofs.SignedIncrWeightedJet

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ContDiff

/-- A weighted suffix-force row and its offset jets keep the factor
of the pair's displacement times the integrated inverse-cube row. -/
theorem signed_incr_suffix_jet_row {Bs : ℕ → ℝ} {KR : Pos → Pos}
    (R B L V M : ℝ) (h : IsTrunc Bs R KR) (hR : 0<R)
    (hB : 0≤B) (hL : 1≤L) (hV : 0≤V) (hM : 0≤M)
    (S : Set Pos) (hS : IsOpen S) (μ : Measure ℝ)
    (X : ℝ → Pos) (Y Q : ℝ → Pos → Pos) (m : ℝ → ℝ)
    (hY : ∀ t, ContDiff ℝ 2 (Y t)) (hQ : ∀ t, ContDiff ℝ 2 (Q t))
    (hclose : ∀ᵐ t ∂μ, ∀ θ∈Icc (0:ℝ) 1, ∀ x∈S, ‖Y t x+θ • Q t x-X t‖ ≤ B*R)
    (hMap : ∀ᵐ t ∂μ, ∀ θ∈Icc (0:ℝ) 1, ∀ x∈S, ∀ j : ℕ, 1≤j → j≤2 →
      ‖iteratedFDeriv ℝ j (fun x => R⁻¹ • (Y t x+θ • Q t x)) x‖ ≤ L^j)
    (hDisp : ∀ᵐ t ∂μ, ∀ x∈S, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (Q t) x‖ ≤ V)
    (hm : ∀ᵐ t ∂μ, |m t|≤M)
    (hW : Integrable (fun t => ((R+‖X t‖)^3)⁻¹) μ)
    (hMeas : ∀ x∈S, ∀ j ≤ (2:ℕ), AEStronglyMeasurable (fun t =>
      m t • iteratedFDeriv ℝ j (fun y => KR (Y t y+Q t y)-KR (Y t y)) x) μ) :
    let G := fun x => ∫ t, m t • (KR (Y t x+Q t x)-KR (Y t x)) ∂μ
    let C := 2*(max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3))*(1+B)^3*L^2
    ContDiffOn ℝ 2 G S ∧ ∀ x∈S, ∀ j ≤ (2:ℕ),
      ‖iteratedFDeriv ℝ j G x‖ ≤ M*C*2^j*V*(∫ t,((R+‖X t‖)^3)⁻¹ ∂μ) := by
  let C := 2*(max 0 (Bs 1)+max 0 (Bs 2)+max 0 (Bs 3))*(1+B)^3*L^2
  let W := fun t => ((R+‖X t‖)^3)⁻¹
  let D := fun (t : ℝ) (y : Pos) => KR (Y t y+Q t y)-KR (Y t y)
  let F := fun y t => m t • D t y
  let P := fun x t j => iteratedFDeriv ℝ j (F · t) x
  have hc (t : ℝ) : ContDiff ℝ 2 (D t) := by
    have hK : ContDiff ℝ 2 KR := h.smooth.of_le (by norm_num)
    exact (hK.comp ((hY t).add (hQ t))).sub (hK.comp (hY t))
  have hP (t : ℝ) (x : Pos) (j : ℕ) (hj : j≤2) :
      P x t j = m t • iteratedFDeriv ℝ j (D t) x :=
    iteratedFDeriv_const_smul_apply' ((hc t).of_le (by exact_mod_cast hj)).contDiffAt
  have hbound : ∀ᵐ t ∂μ, ∀ x∈S, ∀ j ≤ (2:ℕ), ‖P x t j‖≤(M*C*2^j*V)*W t := by
    filter_upwards [hclose,hMap,hDisp,hm] with t ht hMt hDt htM
    intro x hx j hj
    have hD := signed_incr_trunc_difference_jets R B L V h hR hB hL hV S hS
      (X t) (Y t) (Q t) (hY t) (hQ t) ht hMt hDt
      (fun y _ k hk => (signed_incr_kernel_parameter_jet R h (Y t) (Q t) (hY t) (hQ t) y k hk).aestronglyMeasurable)
    rw [hP t x j hj,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul htM (hD.2 x hx j hj) (norm_nonneg _) hM).trans_eq (by unfold W; ring)
  have hh := signed_incr_weighted_spatial_jets μ S hS 2 F P (fun j => M*C*2^j*V) W hW
    (fun x hx j hj => by rw [show (fun t => P x t j) =
      (fun t => m t • iteratedFDeriv ℝ j (D t) x) from funext fun t => hP t x j hj]; exact hMeas x hx j hj)
    hbound (Filter.Eventually.of_forall fun t => ((hc t).const_smul (m t)).ftaylorSeries.hasFTaylorSeriesUpToOn S)
  exact ⟨hh.1,fun x hx j hj => ((hh.2 x hx j hj).2)⟩

end ChaosF.S7
