module

public import VPFPChaos.Endgame.CalA
public import VPFPChaos.Endgame.OccShell
public import VPFPChaos.Endgame.OccPair
public import VPFPChaos.Endgame.Close
public import VPFPChaos.Endgame.Inner

/-! Improved label and inner-force costs from the occupation estimates. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory Set Filter
open VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}

private theorem liveShell_le_shellObs (S : CompSetting I α Mα Λ T c Cρ Cℓ) (i j : Fin S.N)
    (u : ℝ) (p : Sp S.N) :
    liveShell S i j u p ≤ if (u.toNNReal : ℝ≥0∞) < S.ζ p then
      shellObs I (bR S.N) i j (solAt I p.2 p.1.1 u.toNNReal) else 0 := by
  classical
  by_cases h : (u.toNNReal : ℝ≥0∞) < S.ζ p
  swap
  · simp [liveShell,h]
  let z := solAt I p.2 p.1.1 u.toNNReal
  have hz : S.Z u.toNNReal p = z := by
    unfold CompSetting.Z z
    rw [min_eq_left h.le, ENNReal.toNNReal_coe]
  unfold liveShell shellObs
  rw [ite_eq_left h, ite_eq_left h, hz]
  change shellH I (bR S.N) (fun k => z (pairIndex i j k)) ≤
    ENNReal.ofReal (jb ((z i).2 - (z j).2)) *
      (if rd I.geom (z i).1 (z j).1 ≤ 2*bR S.N then 1 else 0)
  simp only [shellH, pairIndex, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h₂ : rd I.geom (z i).1 (z j).1 ≤ 2*bR S.N
  · by_cases h₁ : bR S.N ≤ rd I.geom (z i).1 (z j).1
    · simp only [h₁,h₂,and_self,ite_true,mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hb := jb_sq ((z i).2-(z j).2)
      have hpos := jb_pos ((z i).2-(z j).2)
      nlinarith [norm_nonneg ((z i).2-(z j).2)]
    · simp [h₁,h₂]
  · simp [h₂]

/-- The occupation estimate gives the expected removed-label cost (N^2 b^2). -/
theorem labels_bound_note (I : Interaction) (hocc : OccStar) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
      ∀ t : ℝ≥0, t ≤ T → ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤
        ENNReal.ofReal (C * (S.N : ℝ)^2 * bR S.N ^ 2) := by
  by_cases hc : c.Ok I T
  swap
  · exact ⟨0,0,fun S => (hc S.hc).elim⟩
  obtain ⟨Ci,hCi⟩ := initial_pair_close I α Mα Λ T c Cρ Cℓ
  obtain ⟨Cs,Ns,hCs⟩ := occ_shell (I := I) hocc T c hc
  let C := 8*max Ci 0 + max Cs 0
  refine ⟨C,max 8 Ns,fun S hN t ht => ?_⟩
  let b := bR S.N
  have hN8 : (8 : ℝ) ≤ S.N := by exact_mod_cast ((le_max_left 8 Ns).trans hN)
  have hn : (1 : ℝ) ≤ S.N := by linarith
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb4 : b ≤ 1/4 := by
    have he : (8 : ℝ) ^ (-(2/3 : ℝ)) = 1/4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hN8 (by norm_num)).trans_eq he
  have hbD : b ≤ Dd S.N := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hpair (i j : Fin S.N) (hij : i ≠ j) :
      S.P {p | Reach S i j p} ≤ ENNReal.ofReal (C*b^2) := by
    have hs := hCs S.N S.fIn S.W S.ζ ((le_max_right 8 Ns).trans hN) S.hstop i j hij b le_rfl hbD
    have hm : (∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, liveShell S i j u p) ∂S.P) ≤
        ENNReal.ofReal (max Cs 0 * b^3) := by
      refine (lintegral_mono fun p => lintegral_mono fun u => liveShell_le_shellObs S i j u p).trans ?_
      exact hs.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hb.le _)))
    have hdiv : ENNReal.ofReal (max Cs 0 * b^3) / ENNReal.ofReal b =
        ENNReal.ofReal (max Cs 0 * b^2) := by
      rw [← ENNReal.ofReal_div_of_pos hb]
      congr 1
      field_simp [hb.ne']
    refine (reach_le_of_shell S i j _ hm).trans ?_
    rw [hdiv]
    have hI := hCi S i j hij (2*b) (by positivity) (by linarith)
    refine (add_le_add_left hI _).trans ?_
    have hI' : Ci * (2*b)^3 ≤ 8*max Ci 0 * b^2 := by
      calc
        _ ≤ max Ci 0 * (2*b)^3 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = 8*max Ci 0 * b^3 := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_succ b 2]
          simpa using mul_le_mul_of_nonneg_left (show b ≤ 1 by linarith) (sq_nonneg b)
    refine (add_le_add_left (ENNReal.ofReal_le_ofReal hI') _).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold C
    ring
  refine (mAct_lintegral_le S t ht _ hpair).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring


private theorem diag_time_le (S : CompSetting I α Mα Λ T c Cρ Cℓ) (K : ℝ) (hK : 0 ≤ K)
    (hk : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ K * dper I.geom x ^ (-2 : ℝ))
    (i j : Fin S.N) :
    ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, pairProd S u.toNNReal p i j j ∂S.P) ≤
      ENNReal.ofReal (K^2) * (∫⁻ p, pairOccupation I T (bR S.N) (Dd S.N) i j p.1.1 p.2 (S.ζ p) ∂S.P) := by
  classical
  have hb : 0 < bR S.N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0 < S.N by have := S.hN; omega)) _
  have hm := pairProd_joint S i j j
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hpoint (p : Sp S.N) :
      (∫⁻ u in Icc (0 : ℝ) T, pairProd S u.toNNReal p i j j) ≤
        ENNReal.ofReal (K^2) * pairOccupation I T (bR S.N) (Dd S.N) i j p.1.1 p.2 (S.ζ p) := by
    let L := {u : ℝ | ENNReal.ofReal u < S.ζ p}
    have hLm : MeasurableSet L := measurableSet_lt ENNReal.measurable_ofReal measurable_const
    let E := Icc (0 : ℝ) T
    let F (u : ℝ) := ENNReal.ofReal (K^2) * occInt I (bR S.N) (Dd S.N) i j p.1.1 p.2 u
    have heq : (∫⁻ u in E, L.indicator F u) =
        ENNReal.ofReal (K^2) * pairOccupation I T (bR S.N) (Dd S.N) i j p.1.1 p.2 (S.ζ p) := by
      rw [lintegral_indicator hLm, Measure.restrict_restrict hLm, pairOccupation_eq]
      have hset : L ∩ E = {u : ℝ | 0 ≤ u ∧ u ≤ T ∧ ENNReal.ofReal u < S.ζ p} := by
        ext u
        simp [L,E,and_comm,and_left_comm,and_assoc]
      rw [hset]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (setLIntegral_mono' measurableSet_Icc fun u hu => ?_).trans_eq heq
    have hnn : (u.toNNReal : ℝ≥0∞) = ENNReal.ofReal u := rfl
    by_cases hζ : (u.toNNReal : ℝ≥0∞) < S.ζ p
    swap
    · simp [pairProd,hζ]
    have hl := hζ.trans_le (S.hstop.le_life p)
    have hZ : S.Z u.toNNReal p = solOf I hl u := by
      rw [CompSetting.Z, min_eq_left hζ.le, ENNReal.toNNReal_coe, solAt_eq_solOf I hl le_rfl,
        Real.coe_toNNReal _ hu.1]
    let x := (solOf I hl u i).1 - (solOf I hl u j).1
    let d := dper I.geom x
    have hL : u ∈ L := by
      change ENNReal.ofReal u < S.ζ p
      exact hζ
    rw [Set.indicator_of_mem hL]
    unfold F occInt
    rw [dite_eq_left hl]
    simp only [pairProd, hζ, ite_true, innerKernelNorm, hZ, ← pow_two]
    change ENNReal.ofReal (‖KbD I (bR S.N) (Dd S.N) x‖^2) ≤
      ENNReal.ofReal (K^2) * (if bR S.N ≤ d ∧ d < Dd S.N then ENNReal.ofReal (d ^ (-4 : ℤ)) else 0)
    by_cases hh : bR S.N ≤ d ∧ d < Dd S.N
    · have hd : 0 < d := hb.trans_le hh.1
      have hn : x ∉ I.geom.periods := fun hx => hd.ne' (Metric.infDist_zero_of_mem hx)
      rw [ite_eq_left hh, ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : ‖KbD I (bR S.N) (Dd S.N) x‖ ≤ K * d ^ (-2 : ℝ) := by
        unfold KbD
        rw [ite_eq_left hh]
        exact hk x hn
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (d ^ (-2 : ℝ)) 2, ← Real.rpow_mul hd.le, ← Real.rpow_intCast]
      norm_num
    · simp [KbD, show ¬ (bR S.N ≤ dper I.geom x ∧ dper I.geom x < Dd S.N) from hh, hh]
  refine (lintegral_mono hpoint).trans_eq ?_
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Time-integrated inner force. The diagonal uses pair occupation, the
off-diagonal retains the fixed-time three-body dual estimate. -/
theorem inner_bound_timeint (I : Interaction) (hocc : OccStar) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
    ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, ENNReal.ofReal (∑ i ∈ S.Iact u.toNNReal p,
      ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, KbD I (bR S.N) (Dd S.N)
        ((S.Z u.toNNReal p i).1 - (S.Z u.toNNReal p j).1)‖^2) ∂S.P) ≤
      ENNReal.ofReal (C * (bR S.N ^ (-(1 : ℝ)) + (S.N : ℝ) ^ (1+1/256 : ℝ) * Dd S.N ^ (2*(d0-2)))) := by
  by_cases hc : c.Ok I T
  swap
  · exact ⟨0,0,fun S => (hc S.hc).elim⟩
  have hShell : OccShellStatement I := fun t c hc => occ_shell hocc t c hc
  obtain ⟨Cd,Nd,hCd⟩ := occ_pair_of hShell T c hc
  obtain ⟨Ct,Nt,hCt⟩ := inner_integrals I c.A c.l0 hc.1 hc.2.1
  obtain ⟨K,hK,hKb⟩ := kernel_bounds I
  let A := K^2 * max Cd 0
  let B := (T : ℝ) * ((c.C0 ^ 3 : ℝ) ^ (1/256 : ℝ)) * max Ct 0
  refine ⟨max A B,max Nd Nt,fun S hN => ?_⟩
  have hn : 0 < (S.N : ℝ) := by exact_mod_cast (show 0 < S.N by have := S.hN; omega)
  have hC0 : 0 ≤ c.C0 := by linarith [hc.2.2.2.2.2.2]
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (le_max_right _ _)
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg T.2 (Real.rpow_nonneg (pow_nonneg hC0 _) _)) (le_max_right _ _)
  let L := bR S.N ^ (-(1 : ℝ))
  let M := (S.N : ℝ) ^ (1/256 : ℝ) * Dd S.N ^ (2*(d0-2))
  have hL : 0 ≤ L := Real.rpow_nonneg (Real.rpow_nonneg hn.le _) _
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg (Real.rpow_nonneg hn.le _) _)
  have hLeq : L = (S.N : ℝ) ^ (2/3 : ℝ) := by
    unfold L bR
    rw [← Real.rpow_mul hn.le]
    norm_num
  have hd (i j : Fin S.N) (hij : i ≠ j) :
      ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, pairProd S u.toNNReal p i j j ∂S.P) ≤ ENNReal.ofReal (A*L) := by
    refine (diag_time_le S K hK (fun x hx => (hKb x hx).1) i j).trans ?_
    have h := hCd S.N S.fIn S.W S.ζ ((le_max_left Nd Nt).trans hN) S.hstop i j hij
    have hh : Cd * (S.N : ℝ) ^ (2/3 : ℝ) ≤ max Cd 0 * L := by
      rw [← hLeq]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hL
    refine (mul_le_mul_right (h.trans (ENNReal.ofReal_le_ofReal hh)) (ENNReal.ofReal (K^2))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold A
    ring
  have ho (i j l : Fin S.N) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
      ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, pairProd S u.toNNReal p i j l ∂S.P) ≤ ENNReal.ofReal (B*M) := by
    have htime (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
        (∫⁻ p, pairProd S u.toNNReal p i j l ∂S.P) ≤
          ENNReal.ofReal (((c.C0^3 : ℝ) ^ (1/256 : ℝ)) * (max Ct 0 * M)) := by
      have htu : u.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
      have h₂ := (pairProd_dual S u.toNNReal htu i j l hij hil).2 hjl
      have ht := (hCt S.N ((le_max_right Nd Nt).trans hN) c.κ T u.toNNReal hc.2.2.1
        (by simpa [mul_comm] using hc.2.2.2.1) htu).2
      have hbound : ENNReal.ofReal (Ct * (S.N : ℝ)^(1/256:ℝ) * Dd S.N ^ (2*(d0-2))) ≤
          ENNReal.ofReal (max Ct 0 * M) := by
        rw [mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
      refine (h₂.trans (mul_le_mul_right (ht.trans hbound) _)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hC0 _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hC0 _) _)]
    refine (setLIntegral_mono' measurableSet_Icc htime).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold B
    ring
  refine (inner_lintegral_time_le S _ _ hd ho).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn.le,
    ← ENNReal.ofReal_add (mul_nonneg hA hL) (mul_nonneg hn.le (mul_nonneg hB hM))]
  apply ENNReal.ofReal_le_ofReal
  have hNM : (S.N : ℝ)*M = (S.N : ℝ)^(1+1/256:ℝ)*Dd S.N ^ (2*(d0-2)) := by
    unfold M
    rw [Real.rpow_add hn, Real.rpow_one, mul_assoc]
  rw [← hNM, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) ?_
  rw [show (S.N : ℝ)*(B*M) = B*((S.N : ℝ)*M) by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hn.le hM)


private theorem innerSq_joint_measurable (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    Measurable (fun q : ℝ × Sp S.N => S.innerSq q.1.toNNReal q.2) := by
  classical
  have hz : Measurable (Function.uncurry S.Z) :=
    measurable_uncurry_of_continuous_of_measurable (Z_continuous S)
      (fun t => (S.hstop.adapted t).mono (VPFPChaos.Dynkin.filt_le _) le_rfl)
  let Z (q : ℝ × Sp S.N) := S.Z q.1.toNNReal q.2
  have hZ : Measurable Z :=
    hz.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hx (i : Fin S.N) : Measurable (fun q => (Z q i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp hZ)
  let K := KbD I (bR S.N) (Dd S.N)
  have hK : Measurable K := by
    unfold K KbD
    exact Measurable.ite ((measurableSet_le measurable_const (measurable_dper I.geom)).inter
      (measurableSet_lt (measurable_dper I.geom) measurable_const)) (kernel_measurable I) measurable_const
  let F (i : Fin S.N) (q : ℝ × Sp S.N) :=
    ‖(S.N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, K ((Z q i).1 - (Z q j).1)‖^2
  have hF (i : Fin S.N) : Measurable (F i) :=
    ((measurable_const (a := (S.N : ℝ)⁻¹)).smul
      (Finset.measurable_sum _ fun j _ => hK.comp ((hx i).sub (hx j)))).norm.pow_const 2
  have htime : Measurable (fun q : ℝ × Sp S.N => (q.1.toNNReal : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_fst)
  have hAct (i : Fin S.N) : MeasurableSet {q : ℝ × Sp S.N | i ∈ S.Iact q.1.toNNReal q.2} := by
    have hτ := VPFPChaos.Dynkin.measurable_stopTime' ((delta_good S).2.2.2 i)
    have hset : {q : ℝ × Sp S.N | i ∈ S.Iact q.1.toNNReal q.2} =
        {q | (q.1.toNNReal : ℝ≥0∞) < S.ζ q.2} ∩ {q | (q.1.toNNReal : ℝ≥0∞) < S.tau i q.2} := by
      ext q
      by_cases hq : (q.1.toNNReal : ℝ≥0∞) < S.ζ q.2 <;> simp [CompSetting.Iact,hq]
    rw [hset]
    exact (measurableSet_lt htime (S.hstop.meas.comp measurable_snd)).inter
      (measurableSet_lt htime (hτ.comp measurable_snd))
  have hEq (q : ℝ × Sp S.N) : S.innerSq q.1.toNNReal q.2 =
      ∑ i, if i ∈ S.Iact q.1.toNNReal q.2 then F i q else 0 := by
    change ∑ i ∈ S.Iact q.1.toNNReal q.2, F i q = _
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  simp_rw [hEq]
  exact Finset.measurable_sum _ fun i _ => Measurable.ite (hAct i) (hF i) measurable_const

private theorem innerCost_time_integrable_le (S : CompSetting I α Mα Λ T c Cρ Cℓ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, ENNReal.ofReal (S.innerSq u.toNNReal p) ∂S.P)
        ≤ ENNReal.ofReal B) :
    IntervalIntegrable (fun u : ℝ => S.innerCost u.toNNReal) volume 0 T ∧
      (∫ u in (0 : ℝ)..(T : ℝ), S.innerCost u.toNNReal) ≤ B := by
  let F (u : ℝ) := S.innerCost u.toNNReal
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have hm : Measurable F := (innerSq_joint_measurable S).stronglyMeasurable.integral_prod_right'.measurable
  have h0 (u : ℝ) : 0 ≤ F u := S.innerCost_nonnegative _
  have hEq (u : ℝ) : ENNReal.ofReal (F u) = ∫⁻ p, ENNReal.ofReal (S.innerSq u.toNNReal p) ∂S.P :=
    ofReal_integral_eq_lintegral_ofReal (S.innerSq_integrable (delta_good S) u.toNNReal)
      (Filter.Eventually.of_forall (S.innerSq_nonnegative _))
  have hL : (∫⁻ u, ENNReal.ofReal (F u) ∂μ) ≤ ENNReal.ofReal B := by simp_rw [hEq]; exact h
  have hI : Integrable F μ := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have he (u : ℝ) : ‖F u‖ₑ = ENNReal.ofReal (F u) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (h0 u)]
    simp_rw [he]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).2 ((show IntegrableOn F (Icc (0 : ℝ) (T : ℝ)) volume from hI).mono_set Ioc_subset_Icc_self), ?_⟩
  change (∫ u in (0 : ℝ)..(T : ℝ), F u ∂volume) ≤ B
  calc
    _ = ∫ u in Ioc (0 : ℝ) (T : ℝ), F u :=
      intervalIntegral.integral_of_le (f := F) (μ := volume) T.2
    _ = ∫ u, F u ∂μ := (integral_Icc_eq_integral_Ioc (f := F)
      (μ := volume) (x := (0 : ℝ)) (y := (T : ℝ))).symm
    _ = (∫⁻ u, ENNReal.ofReal (F u) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hm.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    _ = _ := ENNReal.toReal_ofReal hB

/-- Occupation improves the comparison-energy exponent from 17/25 to 2/3. -/
theorem calA_bound_note (I : Interaction) (hocc : OccStar) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
      S.calA T ≤ C * (S.N : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨Cl,Nl,hl⟩ := labels_bound_note I hocc α Mα Λ T c Cρ Cℓ
  obtain ⟨Ci,Ni,hi⟩ := inner_bound_timeint I hocc α Mα Λ T c Cρ Cℓ
  obtain ⟨Cd,hCd,Nd,hd⟩ := integrand_cost_bound I α Mα Λ T c Cρ Cℓ
  let B := 2 + max Cl 0
  let K := (2*I.σ)*Cd
  let A := B + 2*max Ci 0
  refine ⟨K * A * Real.exp (K*T), max (max Nl Ni) Nd, fun S hN => ?_⟩
  have hδ : S.DeltaGood := delta_good S
  have he : S.CompEqOriginal := comp_eq_original S
  have hEt : S.CompEntropyTime := fun t ht => comp_entropy_time S t ht
  have hn : (1 : ℝ) ≤ S.N := by exact_mod_cast (show 1 ≤ S.N by have := S.hN; omega)
  have hn0 : 0 < (S.N : ℝ) := by linarith
  let Q := (S.N : ℝ) ^ (2/3 : ℝ)
  have hQ : 0 ≤ Q := Real.rpow_nonneg hn0.le _
  have hb : 0 < bR S.N := Real.rpow_pos_of_pos hn0 _
  have hD : 0 < Dd S.N := Real.rpow_pos_of_pos hn0 _
  have he_l : (S.N : ℝ)^2 * bR S.N ^ 2 = Q := by
    unfold bR Q
    rw [← Real.rpow_natCast ((S.N : ℝ) ^ (-(2/3 : ℝ))) 2, ← Real.rpow_mul hn0.le,
      ← Real.rpow_natCast (S.N : ℝ) 2, ← Real.rpow_add hn0]
    norm_num
  have he_i : bR S.N ^ (-(1 : ℝ)) = Q := by
    unfold bR Q
    rw [← Real.rpow_mul hn0.le]
    norm_num
  have hfar : (S.N : ℝ) ^ (1+1/256 : ℝ) * Dd S.N ^ (2*(d0-2)) ≤ Q := by
    unfold Dd Q
    rw [← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [d0])
  have hDinv : (Dd S.N)⁻¹ ≤ Q := by
    unfold Dd Q
    rw [← Real.rpow_neg hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hfar' : (S.N : ℝ) * Dd S.N ^ (2*(d0-2)) ≤ Q := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hD.le _)).trans hfar
    nth_rw 1 [← Real.rpow_one (S.N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hLab (t : ℝ≥0) (ht : t ≤ T) : S.labelCost t ≤ max Cl 0 * Q := by
    have hp := hl S (by omega) t ht
    rw [mul_assoc,he_l] at hp
    rw [S.labelCost_eq_lintegral hδ]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)))).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (le_max_right _ _) hQ))
  have hIi := hi S (by omega)
  have hIB : (∫⁻ u in Icc (0 : ℝ) T, (∫⁻ p, ENNReal.ofReal (S.innerSq u.toNNReal p) ∂S.P)) ≤
      ENNReal.ofReal (2*max Ci 0*Q) := by
    refine hIi.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he_i]
    calc
      _ ≤ max Ci 0 * (Q + (S.N : ℝ) ^ (1+1/256 : ℝ) * Dd S.N ^ (2*(d0-2))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hQ
          (mul_nonneg (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hD.le _)))
      _ ≤ max Ci 0 * (Q+Q) := mul_le_mul_of_nonneg_left (add_le_add_right hfar _) (le_max_right _ _)
      _ = _ := by ring
  obtain ⟨hIt,hItB⟩ := innerCost_time_integrable_le S _ (by positivity) hIB
  let r (u : ℝ) := B*Q + S.innerCost u.toNNReal
  have hri : IntervalIntegrable r volume 0 T := intervalIntegrable_const.add hIt
  have hr0 (u : ℝ) (_ : u ∈ Icc (0 : ℝ) T) : 0 ≤ r u :=
    add_nonneg (mul_nonneg (by unfold B; positivity) hQ) (S.innerCost_nonnegative _)
  have hR : ∫ u in (0 : ℝ)..(T : ℝ), r u ≤ A*Q := by
    unfold r
    rw [intervalIntegral.integral_add intervalIntegrable_const hIt,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hT : (T : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr S.hT1
    have hB : 0 ≤ B*Q := mul_nonneg (by unfold B; positivity) hQ
    nlinarith only [mul_le_mul_of_nonneg_right hT hB, hItB, show A = B + 2 * max Ci 0 from rfl]
  have hstep (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : S.drift2 u.toNNReal ≤ Cd * (S.calA u.toNNReal + r u) := by
    have htu : u.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
    refine (hd S hδ he hEt (by omega) u.toNNReal htu).trans (mul_le_mul_of_nonneg_left ?_ hCd)
    unfold r B
    nlinarith only [hDinv,hfar',hLab _ htu]
  have hG := S.calA_source_gronwall hδ hCd r hri hr0 hR hstep
  change S.calA T ≤ K*A*Real.exp (K*T)*Q
  change S.calA T ≤ K*(A*Q)*Real.exp (K*T) at hG
  convert hG using 1
  ring
end VPFPChaos.Endgame
