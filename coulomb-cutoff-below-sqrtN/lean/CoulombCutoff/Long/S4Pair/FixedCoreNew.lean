module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs
public import CoulombCutoff.Long.S4Pair.FixedCoreNewAux
public import CoulombCutoff.Long.S4Pair.R
public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S3Shift.RowsB

/-!
# The fixed-time clause of Proposition 5: the good set in the new variables (node B.2.1)

Step (b) of the proof of `eq:fixed` (rev3 L1086-1087: "proved for independent variables, then
applied to `Z̃`"; node B.2.1): with parameter `A` on `eq:occ`, the new variables `Z̃` satisfy all
the fixed-time estimates collected in `PairEnv.NewGood` outside a set of `μ_t^{⊗N}`-measure
`≤ e^{-Ap}`.  The pieces are `P0_sub_long_le`, `rows_abs_bound` (B.4.10), `pairtotal_bound`
(B.4.5), `taylor_remainder_bound`, `Bi_ei_small`, `replace_bound` (B.4.11), `dot_weight_long`
(B.4.9), `active_and_omission_long` (B.4.8), `position_common_label`, `common_label_long`
(B.4.12), `conditional_second_moment` (B.4.13) and `rowsB_bound` (B.3.4, for `J_i ≤ 1/4`), each
with parameter `A + 1`; the union of the thirteen exceptional sets has measure
`≤ 13 e^{-(A+1)p} ≤ e^{-Ap}` for `N ≥ N₀`.

Differs from the paper: none; the exponent `c` is the minimum of the `≪` exponents of the
pieces (each chosen before `Cb`, `σ` and `A`), `K` the maximum of their constants `C_A`, and
`CU = 2|C|` for the constant `C` of `eq:pairtotal`, so that `C (A + 1) ≤ CU A`.

Main declarations: `fixedCore_newGood`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- **The good set in the new variables** (rev3 L1086-1446; B.2.1 (b)); see the module docstring.
Risk M (bookkeeping of thirteen exceptional sets). -/
theorem fixedCore_newGood :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → σ ≤ c₂ → ∃ CU : ℝ, 0 ≤ CU ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ →
      ∀ t ∈ Icc (0 : ℝ) T,
        Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
            {Zn | OccupationCondition β C₁ C₂ Zn ∧ ¬ e.NewGood N t Zn Cb σ K c₂ (CU * A)} ≤
          ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨c0, hc0, H0⟩ := P0_sub_long_le ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c1, hc1, H1⟩ := pairtotal_bound ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c2, hc2, H2⟩ := rows_abs_bound ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c3, hc3, H3⟩ := taylor_remainder_bound ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c4, hc4, H4⟩ := Bi_ei_small ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c5, hc5, H5⟩ := replace_bound ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c6, hc6, H6⟩ := dot_weight_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c7, hc7, H7⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c8, hc8, H8⟩ := position_common_label ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c9, hc9, H9⟩ := common_label_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c10, hc10, H10⟩ := conditional_second_moment ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨min c0 (min c1 (min c2 (min c3 (min c4 (min c5 (min c6 (min c7 (min c8 (min c9 c10))))))))),
    ?_, ?_⟩
  · simp only [lt_min_iff]; exact ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩
  set cm := min c0 (min c1 (min c2 (min c3 (min c4 (min c5 (min c6 (min c7 (min c8
    (min c9 c10))))))))) with hcm
  have hm0 : cm ≤ c0 := by simp [hcm]
  have hm1 : cm ≤ c1 := by simp [hcm]
  have hm2 : cm ≤ c2 := by simp [hcm]
  have hm3 : cm ≤ c3 := by simp [hcm]
  have hm4 : cm ≤ c4 := by simp [hcm]
  have hm5 : cm ≤ c5 := by simp [hcm]
  have hm6 : cm ≤ c6 := by simp [hcm]
  have hm7 : cm ≤ c7 := by simp [hcm]
  have hm8 : cm ≤ c8 := by simp [hcm]
  have hm9 : cm ≤ c9 := by simp [hcm]
  have hm10 : cm ≤ c10 := by simp [hcm]
  intro Cb hCb σ hσ hσc
  obtain ⟨C0, H0⟩ := H0 σ hσ
  obtain ⟨C1, H1⟩ := H1 σ hσ
  obtain ⟨C2, H2⟩ := H2 σ hσ
  obtain ⟨C3, H3⟩ := H3 Cb hCb σ hσ
  obtain ⟨C4, H4⟩ := H4 Cb hCb σ hσ
  obtain ⟨C5, H5⟩ := H5 Cb hCb σ hσ
  obtain ⟨C6, H6⟩ := H6 Cb hCb σ hσ
  obtain ⟨C7, H7⟩ := H7 Cb hCb σ hσ
  obtain ⟨C8, H8⟩ := H8 Cb hCb σ hσ
  obtain ⟨C9, H9⟩ := H9 Cb hCb σ hσ
  obtain ⟨C10, H10⟩ := H10 Cb hCb σ hσ
  refine ⟨2 * |C1|, by positivity, ?_⟩
  intro A hA C₁ C₂ hC₁
  have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
  obtain ⟨CA0, M0, H0⟩ := H0 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA1, M1, H1⟩ := H1 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA2, M2, H2⟩ := H2 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA3, M3, H3⟩ := H3 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA4, M4, H4⟩ := H4 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA5, M5, H5⟩ := H5 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA6, M6, H6⟩ := H6 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA7, M7, H7⟩ := H7 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA8, M8, H8⟩ := H8 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA9, M9, H9⟩ := H9 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨CA10, M10, H10⟩ := H10 (A + 1) hA1 C₁ C₂ hC₁
  obtain ⟨cR, hcR, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨CσR, MR, HR⟩ := HR σ hσ (A + 1) hA1
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 ≤ κ := hD.κ_mem.1.le
  have hev : ∀ᶠ N : ℕ in atTop, Real.log 13 ≤ pLong β κ N ∧ lScale N ^ (-cR) ≤ 1 / 4 := by
    refine ((fixedCoreNew_tendsto_pLong hβ hκ).eventually_ge_atTop _).and ?_
    have h := (tendsto_rpow_neg_atTop hcR).comp fixedCoreNew_tendsto_lScale
    exact h.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨M11, hM11⟩ := eventually_atTop.1 hev
  obtain ⟨K, hK0, hKa0, hKa1, hKa2, hKa3, hKa4, hKa5, hKa6, hKa7, hKa8, hKa9, hKa10⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ CA0 ≤ K ∧ CA1 ≤ K ∧ CA2 ≤ K ∧ CA3 ≤ K ∧ CA4 ≤ K ∧ CA5 ≤ K ∧ CA6 ≤ K ∧
        CA7 ≤ K ∧ CA8 ≤ K ∧ CA9 ≤ K ∧ CA10 ≤ K :=
    ⟨max 0 (max CA0 (max CA1 (max CA2 (max CA3 (max CA4 (max CA5 (max CA6 (max CA7
      (max CA8 (max CA9 CA10)))))))))), by simp⟩
  refine ⟨K, hK0,
    max (max (max (max M0 M1) (max M2 M3)) (max (max M4 M5) (max M6 M7)))
      (max (max (max M8 M9) (max M10 MR)) M11), ?_⟩
  intro f φ N Kε ob hS hN e he t ht
  subst he
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hN0, hN1⟩, ⟨hN2, hN3⟩⟩, ⟨⟨hN4, hN5⟩, ⟨hN6, hN7⟩⟩⟩,
    ⟨⟨⟨hN8, hN9⟩, ⟨hN10, hNR⟩⟩, hN11⟩⟩ := hN
  have hN1' : 1 ≤ N := le_trans (by norm_num) hS.two_le
  obtain ⟨hpN, hLN⟩ := hM11 N hN11
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have e0 := H0 f φ N Kε ob hS hN0 t ht
  have e1 := H1 f φ N Kε ob hS hN1 t ht
  have e2 := H2 f φ N Kε ob hS hN2 t ht
  have e3 := H3 f φ N Kε ob hS hN3 t ht
  have e4 := H4 f φ N Kε ob hS hN4 t ht
  have e5 := H5 f φ N Kε ob hS hN5 t ht
  have e6 := H6 f φ N Kε ob hS hN6 t ht
  have e7 := H7 f φ N Kε ob hS hN7 t ht
  have e8 := H8 f φ N Kε ob hS hN8 t ht
  have e9 := H9 f φ N Kε ob hS hN9 t ht
  have e10 := H10 f φ N Kε ob hS hN10 t ht
  have eR := HR f φ hLS N hNR t ht
  set p := pLong β κ N with hp
  have hp0 : 0 < p := lt_of_lt_of_le (Real.log_pos (by norm_num)) hpN
  have hq : (0 : ℝ) ≤ Real.exp (-((A + 1) * p)) := (Real.exp_pos _).le
  have h13 : (12 : ℝ) * Real.exp (-((A + 1) * p)) ≤ Real.exp (-(A * p)) := by
    have h1 : Real.exp (-((A + 1) * p)) = Real.exp (-p) * Real.exp (-(A * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (12 : ℝ) * Real.exp (-p) ≤ 1 := by
      have : Real.exp (Real.log 13) ≤ Real.exp p := Real.exp_le_exp.2 hpN
      rw [Real.exp_log (by norm_num)] at this
      rw [Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    rw [h1, ← mul_assoc]
    calc 12 * Real.exp (-p) * Real.exp (-(A * p)) ≤ 1 * Real.exp (-(A * p)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := one_mul _
  refine le_trans (measure_mono ?_)
    ((fixedCoreNew_union12 _ hq e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 eR).trans
      (ENNReal.ofReal_le_ofReal h13))
  rintro Z ⟨hocc, hn⟩
  by_contra hcon
  simp only [Set.mem_union, not_or] at hcon
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩, nR⟩ := hcon
  have p0 := fixedCoreNew_good_of_notMem hocc n0
  have p1 := fixedCoreNew_good_of_notMem hocc n1
  have p2 := fixedCoreNew_good_of_notMem hocc n2
  have p3 := fixedCoreNew_good_of_notMem hocc n3
  have p4 := fixedCoreNew_good_of_notMem hocc n4
  have p5 := fixedCoreNew_good_of_notMem hocc n5
  have p6 := fixedCoreNew_good_of_notMem hocc n6
  have p7 := fixedCoreNew_good_of_notMem hocc n7
  have p8 := fixedCoreNew_good_of_notMem hocc n8
  have p9 := fixedCoreNew_good_of_notMem hocc n9
  have p10 := fixedCoreNew_good_of_notMem hocc n10
  have pR := fixedCoreNew_good_of_notMem hocc nR
  have hpn : 0 ≤ p := hp0.le
  apply hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fixedCoreNew_mono_p hN1' hKa0 hK0 hm0 hpn p0
  · exact fixedCoreNew_mono_p hN1' hKa1 hK0 hm1 hpn p1.1
  · refine p1.2.trans (mul_le_mul_of_nonneg_right ?_ hpn)
    nlinarith [abs_nonneg C1, le_abs_self C1]
  · exact fixedCoreNew_mono_sigma hKa3
      (Finset.sum_nonneg fun i _ => sq_nonneg _) p3
  · intro i
    exact (pR.2.2.1 i).trans hLN
  · intro ev hres
    exact fixedCoreNew_mono_p hN1' hKa4 hK0 hm4 hpn (p4 ev hres)
  · intro ev hres
    exact fixedCoreNew_mono_p hN1' hKa5 hK0 hm5 hpn (p5 ev hres)
  · intro ev hres
    exact fixedCoreNew_mono_p hN1' hKa6 hK0 hm6 hpn (p6 ev hres).2.2.2.2
  · intro 𝒢 hG
    obtain ⟨a1, a2, a3, a4⟩ := p7 𝒢 hG
    refine ⟨fixedCoreNew_mono_sigma hKa7 hpn a1, a2, fun i hi => ?_⟩
    have hw := lt_of_lt_of_eq (one_pos : (0 : ℝ) < 1) (a2 i hi).symm
    obtain ⟨b1, b2, b3, -⟩ := a3 i hw
    refine ⟨fixedCoreNew_mono_sigma hKa7 ?_ b1, fixedCoreNew_mono_sigma hKa7 ?_ b2,
      fixedCoreNew_mono_sigma hKa7 ?_ b3⟩
    · exact mul_nonneg (mul_nonneg (fixedCoreNew_D0Long_nonneg _ _)
        (fixedCoreNew_tauLong_nonneg _ _ _)) (fixedCoreNew_MLong_nonneg _ _)
    · exact mul_nonneg (fixedCoreNew_D0Long_nonneg _ _) (fixedCoreNew_MLong_nonneg _ _)
    · exact mul_nonneg (fixedCoreNew_D0Long_nonneg _ _) (fixedCoreNew_AStarLong_nonneg _ _ _)
  · intro i
    obtain ⟨-, r2, r3⟩ := p2 i
    refine fixedCoreNew_mono_rows hN1' hKa2 hK0 hm2 ?_ r3 r2
    exact add_nonneg (fixedCoreNew_tauLong_nonneg _ _ _)
      (div_nonneg (fixedCoreNew_pLong_nonneg _ _ _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fixedCoreNew_tauLong_nonneg _ _ _))
          (fixedCoreNew_cutoffScale_nonneg _ _)))
  · intro ev hres 𝒢 hG
    exact fixedCoreNew_mono_p hN1' hKa8 hK0 hm8 hpn (p8 (hσc.trans hm8) ev hres 𝒢 hG)
  · intro ev hres 𝒢 hG
    exact fixedCoreNew_mono_p hN1' hKa9 hK0 hm9 hpn (p9 (hσc.trans hm9) ev hres 𝒢 hG)
  · intro ev hres 𝒢 hG
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (p10 (hσc.trans hm10) ev hres 𝒢 hG)
    intro ξ hξ
    rw [Finset.mem_filter] at hξ ⊢
    exact ⟨hξ.1, fun hall => hξ.2 hall.2.2.2.2⟩

end CoulombCutoff
