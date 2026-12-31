module

public import RieszChaos.ProofsB.Cut.ChargeMeas
public import RieszChaos.ProofsB.Cut.TreeOccurrenceTail
public import RieszChaos.ProofsB.Cut.TreeProductIntegrable

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

theorem cut_charge_disjoint_tail (D : CutTrial) (hD : cut_forest_ordinary D)
    {δ : ℝ} (hδ : 0 < δ) (p : ℝ) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ f : Fin 64 → CutChargeIndex N,
    let X := fun Z => ∏ i, cut_charge_piece D n s (f i) Z
    Integrable X (productLaw (D.F N) s N) ∧
    (∫ Z in (cut_tri_good_marks D s N δ)ᶜ, X Z ∂productLaw (D.F N) s N) ≤ C*(N:ℝ)^(-p) := by
  obtain ⟨C,hC,H⟩ := cut_tree_occurrence_tail D hD hδ p
  obtain ⟨_,_,H'⟩ := cut_tree_impulse_tail D hD hδ 32 p
  obtain ⟨_,_,_,_,HM⟩ := cut_tree_impulse_envelope D hD
  refine ⟨C,hC,?_⟩
  filter_upwards [H,H',eventually_ge_atTop (1:ℕ)] with N H H' hN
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
  have hi : Integrable (fun Z => ∏ a, Q a Z) (productLaw (D.F N) s N) :=
    cut_tree_product_integrable Q (fun a => (HM N hN s hs n hn _ _ (hij a)).1)
      (fun a Z => intervalIntegral.integral_nonneg (signH_pos D.row hN).le
        (fun _ _ => abs_nonneg _))
      (fun a => by simpa only [Fintype.card_fin] using (H' s hs n hn _ _ (hij a)).1)
  have hX : Integrable X (productLaw (D.F N) s N) := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun Z => by rw [Real.norm_eq_abs,abs_of_nonneg (hx Z)]; exact hdom Z)
  exact ⟨hX, (integral_mono hX.integrableOn hi.integrableOn hdom).trans (H s hs n hn i j hij)⟩

end RieszChaos.ProofsB
