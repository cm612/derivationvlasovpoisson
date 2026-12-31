module

public import RieszChaos.ProofsB.Cut.PathRepCap

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- A discarded prediction can be bounded by its actual integrated
occupation cap on the marked good law. -/
theorem cut_path_tree_discard_impulse (D : CutTrial) (hlip : cut_path_lip_at D)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j → ∀ Z ∈ cut_tri_good_marks D s N δ,
    (∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|) ≤
      C*(N:ℝ)^η * signA D.row N^(-1+(D.row.d:ℝ)) := by
  obtain ⟨δ,hδ,C,hC,H⟩ := cut_path_rep_cap D hlip (show 0 < η/2 by positivity)
  obtain ⟨L,hL,Hlog⟩ := cut_repeat_dyadic_count (η/2) (by positivity)
  refine ⟨δ,hδ,2*C*L,by positivity,?_⟩
  filter_upwards [H,Hlog,eventually_ge_atTop (1:ℕ)] with N H Hlog hN
  intro s hs n hn i j hij Z hz
  let I := Finset.range (Nat.log 2 N + 2)
  let r := fun k : ℕ => signRstar D.row N / (2:ℝ)^k
  let h := signH D.row N
  let Y := fun u => ‖cut_tree_position D n N s i j u Z‖
  let F := fun u => |cut_raw D n N s i j u Z|
  let K := fun k => ∫ u in (0:ℝ)..h, cut_tree_shell_raw D n N s i j (r k) u Z
  have hh := (signH_pos D.row hN).le
  have hc := (cut_triple_raw_continuousOn D n N hN s hs i j hij Z
    (cut_triple_symbol_continuous D N hN)).abs
  have hF : IntervalIntegrable F volume 0 h := ContinuousOn.intervalIntegrable (by
    rw [uIcc_of_le hh]; exact hc)
  have hY : Measurable Y := by
    have hp (a : Fin N) : Measurable (fun u => predictedPath D.α D.χ D.row D.flow.Φ n s N i j a u Z) :=
      (cut_meas_predictedPath (α := D.α) D.hχ D.row D.flow.measurable n N i j a).comp
        (measurable_id.prodMk (measurable_const (a := (s,Z))))
    exact ((measurable_fst.comp (hp i)).sub (measurable_fst.comp (hp j))).norm
  have hK (k : ℕ) : IntervalIntegrable
      (cut_tree_shell_raw D n N s i j (r k) · Z) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
    let S := {u | r k ≤ Y u ∧ Y u ≤ 2*r k}
    have hS : MeasurableSet S := (measurableSet_le measurable_const hY).inter
      (measurableSet_le hY measurable_const)
    have heq : (fun u => cut_tree_shell_raw D n N s i j (r k) u Z) = S.indicator F := by
      funext u
      by_cases H : u ∈ S
      · exact (ite_eq_left H).trans (indicator_of_mem H F).symm
      · exact (ite_eq_right H).trans (indicator_of_notMem H F).symm
    rw [heq]
    exact hF.1.indicator hS
  have hsup (u : ℝ) (_ : u ∈ Ioc 0 h) (hu : F u ≠ 0) :
      signA D.row N ≤ Y u ∧ Y u ≤ 2*signRstar D.row N := by
    have H' := cut_repeat_active_support (a := fun t => D.a N (flowClamp D.T t))
      D.hχ D.hrow D.flow n s hN i j u Z (fun he => hu (by simp [F,cut_raw,he]))
    exact ⟨H'.1,H'.2.1⟩
  have hcover := cut_repeat_shell_cover (signA_pos D.row hN) hh
    (cut_repeat_shell_scale D.row D.hrow hN) Y F (fun _ => abs_nonneg _) hsup hF
    (fun k _ => hK k)
  let a := signA D.row N
  let d : ℝ := D.row.d
  let X := (N:ℝ)^(η/2)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 < a := signA_pos D.row hN
  have hR := signRstar_pos D.row hN
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hd' : d ≤ 1 := by
    have he := D.hrow
    rcases he with he | he <;> norm_num [d,he,scalesRowSubcritical,scalesRowCoulomb]
  have hm : (I.card:ℝ) ≤ L*X := by
    change ‖(I.card:ℝ)‖ ≤ L*X*‖(1:ℝ)‖ at Hlog
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg I.card),norm_one,mul_one] using Hlog
  have hall (k : ℕ) : K k ≤ (C*X) * (2 * a^(-1+d)) := by
    by_cases hk : a ≤ 2*r k
    · have hpos : 0 < r k := by dsimp [r]; positivity
      have hrR : r k ≤ signRstar D.row N := div_le_self hR.le (one_le_pow₀ (by norm_num))
      refine (H s hs n hn i j Z hij hz (r k) hpos hrR).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmono := Real.rpow_le_rpow_of_nonpos (show 0 < a/2 by positivity)
        (show a/2 ≤ r k by linarith) (show -1+d ≤ 0 by linarith)
      refine hmono.trans ?_
      rw [Real.div_rpow ha.le (by norm_num : (0:ℝ) ≤ 2),div_le_iff₀ (by positivity)]
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd
      rw [Real.rpow_zero] at h
      have h₂ : 1 ≤ 2 * (2:ℝ)^(-1+d) := by
        calc
          _ ≤ (2:ℝ)^d := h
          _ = (2:ℝ)^(1+(-1+d)) := by congr 1; ring
          _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
      exact (le_mul_of_one_le_right (Real.rpow_nonneg ha.le _) h₂).trans_eq (by ring)
    · have he : K k = 0 := by
        dsimp only [K]
        rw [intervalIntegral.integral_of_le hh]
        calc
          _ = ∫ _u in Ioc 0 h, (0:ℝ) := by
            apply setIntegral_congr_fun measurableSet_Ioc
            intro u hu
            change (if r k ≤ Y u ∧ Y u ≤ 2*r k then F u else 0) = 0
            split
            · rename_i hshell
              by_contra hnz
              exact hk ((hsup u hu hnz).1.trans hshell.2)
            · rfl
          _ = _ := by simp
      rw [he]
      positivity
  refine hcover.2.trans ?_
  calc
    _ ≤ ∑ _k ∈ I, (C*X) * (2*a^(-1+d)) := Finset.sum_le_sum (fun k _ => hall k)
    _ = (I.card:ℝ) * ((C*X) * (2*a^(-1+d))) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (L*X) * ((C*X) * (2*a^(-1+d))) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by
      have hx : X*X = (N:ℝ)^η := by
        dsimp [X]
        rw [← Real.rpow_add hN']
        congr 1
        ring
      linear_combination (2*C*L*a^(-1+d))*hx

end RieszChaos.ProofsB
