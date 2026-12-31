module

public import RieszChaos.ProofsB.Cut.ChargeMeas
public import RieszChaos.ProofsB.Cut.PathTail
public import RieszChaos.ProofsB.Cut.TreeHighTail
public import RieszChaos.ProofsB.Cut.TreeProductIntegrable

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

theorem cut_path_charge_disjoint_tail (D : CutTrial) (hamp : cut_path_amplitude_at D)
    (ht : cut_path_tail_at D)
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ f : Fin 64 → CutChargeIndex N,
    let X := fun Z => ∏ i, cut_charge_piece D n s (f i) Z
    Integrable X (productLaw (D.F N) s N) ∧
    (∫ Z in (cut_tri_good_marks D s N δ)ᶜ, X Z ∂productLaw (D.F N) s N) ≤ C*(N:ℝ)^(-p) := by
  obtain ⟨C,hC,H⟩ := cut_path_impulse_tail D hamp ht hδ 32 p
  refine ⟨(64:ℝ)^64*C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn f X
  let i := fun a => (f a).1.1
  let j := fun a => (f a).1.2.val
  let Q := fun a => cut_triple_abs_visit D n N s (i a) (j a)
  have hij (a) : i a ≠ j a := (Finset.mem_filter.mp (f a).1.2.property).2.ne
  have hx (Z) : 0 ≤ X Z := Finset.prod_nonneg fun _ _ => cut_charge_nonneg _ _ _ _ _
  have hm : Measurable X := Finset.measurable_fun_prod _ fun _ _ => cut_charge_piece_meas D n s hN _
  have hdom (Z) : X Z ≤ ∏ a, Q a Z :=
    Finset.prod_le_prod₀ (fun _ _ => cut_charge_nonneg _ _ _ _ _) fun a _ =>
      cut_charge_piece_le D n N hN hs (f a) Z
  let μ := productLaw (D.F N) s N
  let E := (cut_tri_good_marks D s N δ)ᶜ
  have hQ (t : Fin 64) (Z : Config N) : 0 ≤ Q t Z :=
    intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  have hmq (t : Fin 64) : Measurable (Q t) := by
    let h := signH D.row N
    have heq : Q t = fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s (i t) (j t) u Z| := by
      funext Z
      exact intervalIntegral.integral_of_le (signH_pos D.row hN).le
    rw [heq]
    exact ((cut_triple_raw_measurable D n N s hN
      (cut_triple_symbol_continuous D N hN).measurable (i t) (j t)).abs.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 h))).measurable
  have hiQ (t : Fin 64) : Integrable (fun Z => Q t Z ^ Fintype.card (Fin 64)) μ := by
    simpa only [Fintype.card_fin] using (H s hs n hn (i t) (j t) (hij t)).1
  have hi : Integrable (fun Z => ∏ t, Q t Z) μ :=
    cut_tree_product_integrable Q hmq hQ hiQ
  have hX : Integrable X μ := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun Z => by rw [Real.norm_eq_abs,abs_of_nonneg (hx Z)]; exact hdom Z)
  have htQ (t : Fin 64) : (∫ Z in E, Q t Z ^ Fintype.card (Fin 64) ∂μ) ≤ C*(N:ℝ)^(-p) := by
    simpa only [Fintype.card_fin] using (H s hs n hn (i t) (j t) (hij t)).2
  have htall := cut_tree_product_tail Q hQ (fun t => (hiQ t).integrableOn) htQ
  refine ⟨hX,(integral_mono hX.integrableOn hi.integrableOn hdom).trans ?_⟩
  simpa only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc] using htall

end RieszChaos.ProofsB
