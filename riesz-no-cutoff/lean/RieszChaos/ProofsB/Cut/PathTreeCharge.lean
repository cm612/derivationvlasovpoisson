module

public import RieszChaos.ProofsB.Cut.PathTreeChargeMass
public import RieszChaos.ProofsB.Cut.PathTreeChargeTail

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset
open scoped ENNReal

set_option maxHeartbeats 500000 in
theorem cut_path_charge_disjoint (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) (hamp : cut_path_amplitude_at D) (ht : cut_path_tail_at D) :
    cut_charge_disjoint_at D := by
  classical
  unfold cut_charge_disjoint_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  obtain ⟨δ,hδ,C,hC,HM⟩ := cut_path_charge_marked_mass D henv hloc (show 0 < n from hn) hη
  obtain ⟨L,hL,HT⟩ := cut_path_charge_disjoint_tail D hamp ht hδ 260
  refine ⟨C+L,add_nonneg hC hL,?_⟩
  filter_upwards [HM,HT,eventually_ge_atTop (1:ℕ)] with N HM HT hN
  intro s hs f hf X
  obtain ⟨hi,ht⟩ := HT s hs n hn f
  refine ⟨hi,?_⟩
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hg : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  have hnn : ∀ Z, 0 ≤ X Z := fun Z => Finset.prod_nonneg (fun _ _ => cut_charge_nonneg D n s _ Z)
  let d := ∏ t, (((N:ℝ)^cut_charge_degree (f t))⁻¹)
  let V := (N:ℝ)^(η-192/100)
  have hgood : (∫ Z in G, X Z ∂μ) ≤ C * V * d := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hi.integrableOn.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by dsimp [V,d]; positivity) (HM s hs f hf)
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  have hdegree (t : Fin 64) : cut_charge_degree (f t) ≤ 4 := by
    unfold cut_charge_degree
    split <;> decide
  have hd : ((N:ℝ)^(-4:ℝ))^64 ≤ d := by
    have he : ((N:ℝ)^(-4:ℝ))^64 = ∏ _ : Fin 64, (N:ℝ)^(-4:ℝ) := by simp
    rw [he]
    unfold d
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro t _
    rw [Real.rpow_neg hn0.le,Real.rpow_ofNat]
    exact inv_anti₀ (pow_pos hn0 _) (pow_le_pow_right₀ hn' (hdegree t))
  have h260 : (N:ℝ)^(-(260:ℝ)) ≤ V*d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by dsimp [V]; positivity))
    unfold V
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by push_cast; linarith)
  have htail : (∫ Z in Gᶜ, X Z ∂μ) ≤ L*V*d :=
    ht.trans ((mul_le_mul_of_nonneg_left h260 hL).trans_eq (by ring))
  rw [← integral_add_compl hg hi]
  refine (add_le_add hgood htail).trans_eq ?_
  have he : (N:ℝ)^η*(N:ℝ)^(-192/100:ℝ) = V := by
    unfold V
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  change _ = (((C+L)*(N:ℝ)^η)*(N:ℝ)^(-192/100:ℝ))*d
  rw [mul_assoc (C+L),he]
  ring

end RieszChaos.ProofsB
