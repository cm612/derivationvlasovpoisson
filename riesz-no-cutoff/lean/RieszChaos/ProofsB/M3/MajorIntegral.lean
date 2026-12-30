module

public import RieszChaos.ProofsB.M3.Majorant

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

theorem mthree_major_integrable {α T C r h s : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 T)
    (x y : Phase) (k : ℕ) :
    IntervalIntegrable (mthree_major α C r Φ s x y k) volume 0 h := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let V : Set ℝ := (fun u : ℝ => (u, y)) ⁻¹' {q : ℝ × Phase |
    ‖position (Φ (micClamp T (s + q.1)) s x) - position (Φ (micClamp T (s + q.1)) s q.2)‖
      ≤ 2 * r}
  have hV : MeasurableSet V :=
    (shgVis_joint (r := r) hf.hT hΦ hs' x).preimage (measurable_id.prodMk measurable_const)
  let G := fun u => C * ((r+u)/r)^k *
    (r ^ (-α) * V.indicator (fun _ => (1 : ℝ)) u + r ^ (3-α))
  have hG : Measurable G := by
    have hv : Measurable (V.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hV
    unfold G
    fun_prop
  have he (u : ℝ) (hu : u ∈ Ioc 0 h) : G u = mthree_major α C r Φ s x y k u := by
    have ht : s+u ∈ profileTimeInterval T :=
      ⟨add_nonneg hs.1 hu.1.le, add_le_add hs.2 (hu.2.trans hh1)⟩
    have hm : u ∈ V ↔ ‖(Φ (s+u) s x).1 - (Φ (s+u) s y).1‖ ≤ 2*r := by
      change ‖(Φ (micClamp T (s+u)) s x).1 - (Φ (micClamp T (s+u)) s y).1‖ ≤ 2*r ↔ _
      rw [micClamp_of_mem ht]
    by_cases hv : u ∈ V
    · simp only [G, mthree_major, indicator_of_mem hv, ite_eq_left (hm.mp hv)]
    · simp only [G, mthree_major, indicator_of_notMem hv, ite_eq_right (mt hm.mpr hv)]
  have hi : IntervalIntegrable G volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    have hBi : IntegrableOn (fun _ : ℝ => mthree_cap α C r h k) (Ioc (0 : ℝ) h) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    apply hBi.mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [he u hu, Real.norm_of_nonneg (mthree_major_nonneg hC hr hu.1.le _ _ _ _ _ _)]
    exact mthree_major_le hC hr (Ioc_subset_Icc_self hu) _ _ _ _ _ _
  apply hi.congr
  intro u hu
  rw [uIoc_of_le hh] at hu
  exact he u hu

end RieszChaos.ProofsB
