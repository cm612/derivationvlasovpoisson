module

public import ChaosF.Section7.Proofs.SignedIncrCoarseVisit
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- The common suffix occupation window is measurable, also for the
restricted time measure, and its cost uses the same truncated speed
as the conditional score estimate. -/
theorem signed_incr_coarse_window {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (i j : Fin N) (a b r : ℝ) (ha : s ≤ a) (hb : b ≤ F.θ) (hr : 0≤r)
    (hw : 0<‖(F.rel s Zh i j F.α).2‖)
    (hslow : 2*Cf*scTau N ≤ ‖(F.rel s Zh i j F.α).2‖/2) :
    let J := Icc a b
    let S := {t ∈ J | ‖(F.rel s Zh i j t).1‖ ≤ r}
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    0<w ∧ MeasurableSet S ∧ (volume.restrict J) S ≤ ENNReal.ofReal (8*r/w) := by
  let J := Icc a b
  let S := {t ∈ J | ‖(F.rel s Zh i j t).1‖ ≤ r}
  let w₀ := ‖(F.rel s Zh i j F.α).2‖
  let w := min 1 w₀
  have hw' : 0<w := lt_min zero_lt_one hw
  have hm : Measurable (fun t : ℝ => ‖(xvRel (F := F) s i j (Zh,t)).1‖) :=
    ((xv_rel_meas s i j P Bs T pad Cf cf h).comp (measurable_const.prodMk measurable_id)).fst.norm
  have hSJ : S = J ∩ {t | ‖(xvRel (F := F) s i j (Zh,t)).1‖ ≤ r} := by
    ext t
    constructor
    · intro ht
      have htime : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans (ha.trans ht.1.1)),
        ht.1.2.trans (hb.trans h.ok.stop)⟩
      exact ⟨ht.1,(by rw [mem_setOf_eq,xv_rel_eq s i j (Zh,t) htime]; exact ht.2)⟩
    · intro ht
      have htime : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans (ha.trans ht.1.1)),
        ht.1.2.trans (hb.trans h.ok.stop)⟩
      exact ⟨ht.1,(by simpa only [mem_setOf_eq,xv_rel_eq s i j (Zh,t) htime] using ht.2)⟩
  have hSm : MeasurableSet S := by
    rw [hSJ]
    exact measurableSet_Icc.inter (measurableSet_le hm measurable_const)
  refine ⟨hw',hSm,?_⟩
  have hh := signed_incr_coarse_visit s Zh P Bs T pad Cf cf h i j a b r ha hb hw hslow
  exact (Measure.restrict_le_self (s:=J) (μ:=(volume : Measure ℝ)) S).trans
    (hh.trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left (by positivity) hw' (min_le_right 1 w₀))))

end ChaosF.S7
