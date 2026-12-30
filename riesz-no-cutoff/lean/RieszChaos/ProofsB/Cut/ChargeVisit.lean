module

public import RieszChaos.ProofsB.Cut.ChargeIndex

@[expose] public section
namespace RieszChaos.ProofsB
open Finset MeasureTheory Set

abbrev CutChargeVisit (N : ℕ) := Σ p : CutRowPair N, ↥(cut_charge_factors p)

def cut_charge_visit (N : ℕ) : CutChargeVisit N ↪ CutTreeBlock N where
  toFun a :=
    let h := (mem_filter.mp a.1.2.property).2.ne
    let hk := mem_predictionIndexSet.mp (mem_product.mp a.2.property).1
    if a.2.val.2 then ⟨a.1.2,a.1.1,some a.2.val.1,h.symm,fun _ he => Option.some.inj he ▸ hk.symm⟩
    else ⟨a.1.1,a.1.2,some a.2.val.1,h,fun _ he => Option.some.inj he ▸ hk⟩
  inj' := by
    rintro ⟨⟨i,⟨j,hj⟩⟩,⟨⟨k,b⟩,hk⟩⟩ ⟨⟨i',⟨j',hj'⟩⟩,⟨⟨k',b'⟩,hk'⟩⟩ h
    have hij := (mem_filter.mp hj).2
    have hij' := (mem_filter.mp hj').2
    cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;>
      cases h <;> first | rfl | exact (lt_asymm hij hij').elim

theorem cut_charge_visit_triple {N : ℕ} (a : CutChargeVisit N) :
    ((cut_charge_visit N) a).k.isSome = true := by
  rcases a with ⟨p,⟨⟨k,b⟩,h⟩⟩
  cases b <;> rfl

theorem cut_charge_visit_marks {N : ℕ} (a : CutChargeIndex N) :
    cut_tree_block_marks (cut_charge_visit N ⟨a.1,a.2.1⟩) = cut_charge_first a := by
  rcases a with ⟨p,⟨⟨k,b⟩,h⟩,d⟩
  cases b
  · rfl
  · exact Finset.insert_comm _ _ _

theorem cut_charge_late_le (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 D.T) (i j : Fin N) (hij : i ≠ j) (Z : Config N) :
    cut_row_late D n N s i j Z ≤ cut_triple_abs_visit D n N s i j Z := by
  rw [cut_triple_abs_visit,intervalIntegral.integral_of_le (signH_pos D.row hN).le]
  have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hi := (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have := signm_pos D.row hN
  exact setIntegral_mono_set hi (ae_of_all _ fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall fun z hz => Ioc_subset_Ioc_left (by positivity) hz)

end RieszChaos.ProofsB
