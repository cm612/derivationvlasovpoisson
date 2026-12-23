module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs
public import CoulombCutoff.Long.S3Shift.Transfer
public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Quadrows
public import CoulombCutoff.Long.S3Shift.Det
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow
public import CoulombCutoff.Long.S4Pair.FixedCoreOrigAux
public import CoulombCutoff.Long.S4Pair.FixedCoreNewAux
public import CoulombCutoff.Long.S3Shift.Inverse

/-!
# The fixed-time clause of Proposition 5: the good set in the original variables (B.2.1)

Step (a) of the proof of `eq:fixed` (rev3 L962-1071, L1073-1087; node B.2.1): outside a set of
`μ_t^{⊗N}`-measure `≤ e^{-Ap}` (`eq:rowsB`, `eq:quadrows`, the enlarged `H⁺` rows of B.3.9), a
configuration `Z` of the original variables satisfying `eq:occ` is good for §3 (`ShiftGood` and
`H⁺` rows); at such `Z`, for every `IsShiftMap` `tl`, the new variables `Z̃ = tl t Z` lie in
`ShiftImage`, `S(Z̃) = Z`, `eq:occ` holds at `Z̃` with constants `(C₁, K C₂)`, and the cutoff of
`eq:inverse` is one near `t` along every particle trajectory through `Z` (`CutoffNear`).

* `fixedCore_continuousAt_bPlusRow`: `s ↦ B⁺_i(s, Ψ_{s-t} Z)` is continuous at `t` (risk M);
* `fixedCore_origGood`: the statement above.

Differs from the paper: the paper's "the auxiliary cutoff is one on the good set" is used along
the trajectory near `t` (`CutoffNear`, needed for `eq:res`), via the continuity of `B⁺` and
`velocityChange_exists` (ii) with constant `2 C_σ` and the trivial occupation constant
`C₂ = N/log 2`.

Main declarations: `fixedCore_continuousAt_bPlusRow`, `fixedCore_origGood`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- **`B⁺` is continuous along the particle flow** (rev3 L1006-1008; B.2.1 (a)): for the data of
§4, `s ↦ B⁺_i(s, Ψ_{s-t} Z)` is continuous at `t`.  Informal proof: `B⁺_{ik}(s, z, z') =
(C/N) ∫_0^m χ(|R_{-u}|/(4m)) (ε² + |R_{-u}|²)⁻¹ du` with `R_{-u} = x(φ_{s-u,s} z) - x(φ_{s-u,s} z')`;
the integrand is jointly continuous in `(u, s, z, z')` (`IsVlasovCharacteristic.continuous`,
`χ ∈ C²`, `ε > 0`), so the parametric interval integral is continuous
(`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous`); `s ↦ Ψ_{s-t} Z` is
continuous (`IsParticleFlow.long_facts`).  Risk M. -/
theorem fixedCore_continuousAt_bPlusRow {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (Cb : ℝ) {Ψ : ℝ → Config N → Config N}
    (hΨ : IsParticleFlow Kε Ψ) (t : ℝ) (Z : Config N) (i : Fin N) :
    ContinuousAt (fun s => (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
      (cutoffScale β N) (mLong β κ N) s (Ψ (s - t) Z) i) t := by
  have hω : ω = 1 ∨ ω = -1 := by
    rcases hD.ω_mem with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hS.two_le)
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hN _
  have hΨc : Continuous (Function.uncurry Ψ) :=
    (IsParticleFlow.long_facts hε hS.kernel hΨ).2.1
  have hφc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  have hZ : Continuous (fun s : ℝ => Ψ (s - t) Z) :=
    hΨc.comp (by fun_prop : Continuous fun s : ℝ => (s - t, Z))
  have hpath : ∀ k : Fin N, Continuous (fun p : ℝ × ℝ =>
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).pathAt p.1 (-p.2)
        ((Ψ (p.1 - t) Z) k)) := by
    intro k
    have hk : Continuous (fun p : ℝ × ℝ => (Ψ (p.1 - t) Z) k) :=
      (continuous_apply k).comp (hZ.comp continuous_fst)
    exact hφc.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + -p.2).prodMk
      (continuous_fst.prodMk hk))
  refine Continuous.continuousAt ?_
  unfold AvgCtx.bPlusRow AvgCtx.bPlusPair
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.mul continuous_const ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 _
  have hR : Continuous (fun p : ℝ × ℝ =>
      ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos p.1 (-p.2)
        ((Ψ (p.1 - t) Z) i) ((Ψ (p.1 - t) Z) k)‖) := by
    unfold AvgCtx.relPos
    exact ((continuous_fst.comp (hpath i)).sub (continuous_fst.comp (hpath k))).norm
  have hχc : Continuous χ := hD.profile.contDiff.continuous
  refine Continuous.mul (hχc.comp (hR.div_const _)) ?_
  refine Continuous.inv₀ (by fun_prop) fun p => by positivity

/-- **The good set in the original variables** (rev3 L962-1071; B.2.1 (a)); see the module
docstring.  Informal proof: `G` is `ShiftGood` (constants `C_σ ≥ 1` of `eq:rowsB`, exponent
`2c₀ = min` of the exponents of `eq:rowsB`, `eq:quadrows`, B.3.9) together with the `H⁺` rows;
its complement in `eq:occ` is covered by the three exceptional sets with parameter `A + 1`,
`3 e^{-(A+1)p} ≤ e^{-Ap}`.  At `Z ∈ G`: `velocityChange_exists` (ii) gives the cutoff one,
`|ṽ - v| ≤ η` and `eq:occ` with `K C₂` at `Z̃`; `shiftImage_of_good` gives `S(Z̃) = Z` and
`Z̃ ∈ ShiftImage` with exponent `c₀`; for `t ∈ (0, T)`, `B⁺_i(s, Ψ_{s-t} Z) < 2 C_σ L^σ m M_1` near
`t` (`fixedCore_continuousAt_bPlusRow`), and (ii) at `(s, Ψ_{s-t} Z, tl s (Ψ_{s-t} Z))` with
`2 C_σ` and `C₂ = N/log 2` gives `CutoffNear`.  Risk M (bookkeeping of three exceptional sets
and the quantifier order of §3). -/
theorem fixedCore_origGood :
    ∃ K : ℝ, 0 < K ∧
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ σ₀ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧ 0 < σ₀ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
    ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ CΛ C₁ C₂ : ℝ, 0 < C₁ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ Cσ : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ →
      ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
      ∀ t ∈ Icc (0 : ℝ) T, ∃ G : Set (Config N),
        Measure.pi (fun _ : Fin N => vlasovMeasure e.g t)
            ({Z | OccupationCondition β C₁ C₂ Z} \ G) ≤
          ENNReal.ofReal (Real.exp (-(A * pLong β κ N))) ∧
        ∀ Z ∈ G, OccupationCondition β C₁ C₂ Z →
          e.orig N t (tl t Z) = Z ∧
          tl t Z ∈ ShiftImage e.sctx Kε (vlasovMeasure e.g t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N ∧
          OccupationCondition β C₁ (K * C₂) (tl t Z) ∧
          (t ∈ Ioo (0 : ℝ) T → ∀ Ψ : ℝ → Config N → Config N, IsParticleFlow Kε Ψ →
            e.CutoffNear Cb cc N Ψ t Z) := by
  obtain ⟨Kv, hKv, Hv⟩ := velocityChange_exists
  refine ⟨Kv, hKv, ?_⟩
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨c₁₀, θ, σv, Kd, h1, h2, h3, Hv'⟩ :=
    Hv ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀ Cb hCb
  obtain ⟨σh, c0h, hσh, hc0h, HH⟩ := H_row_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb
  refine ⟨c₁₀, θ, min σv σh, h1, h2, lt_min h3 hσh, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ hσle CΛ C₁ C₂ hC₁
  obtain ⟨-, Hv2⟩ := Hv' c₁ hc₁ hc₁le cc hcc hccle
  obtain ⟨cr, hcr, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨cq, hcq, HQ⟩ := quadrows_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  have hcm : 0 < min cr (min cq c0h) := lt_min hcr (lt_min hcq hc0h)
  refine ⟨min cr (min cq c0h) / 2, by positivity, ?_⟩
  intro A hA
  have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
  obtain ⟨CσR, NR, HR'⟩ := HR σ hσ (A + 1) hA1
  obtain ⟨NQ, HQ'⟩ := HQ (A + 1) hA1
  obtain ⟨NH, HH'⟩ := HH σ hσ (hσle.trans (min_le_right _ _)) CΛ C₁ C₂ hC₁ (A + 1) hA1
  obtain ⟨NI, HI⟩ := shiftImage_of_good ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀ Cb hCb σ
    (max 1 |CσR|) (min cr (min cq c0h)) C₁ C₂ CΛ hcm
  obtain ⟨NV1, HV1⟩ := Hv2 σ hσ (hσle.trans (min_le_left _ _)) (max 1 |CσR|)
  obtain ⟨NV2, HV2⟩ := Hv2 σ hσ (hσle.trans (min_le_left _ _)) (2 * max 1 |CσR|)
  have hβ : 1 / 2 ≤ β := hD.β_mem.1
  have hκ : 0 ≤ κ := hD.κ_mem.1.le
  obtain ⟨N1, hN1⟩ := eventually_atTop.1
    ((fixedCoreNew_tendsto_pLong hβ hκ).eventually_ge_atTop (Real.log 3))
  refine ⟨max 1 |CσR|, max (max (max NR NQ) (max NH NI)) (max (max NV1 NV2) N1), ?_⟩
  intro f φ N Kε ob hS hN e he tl htl t ht
  subst he
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNR, hNQ⟩, ⟨hNH, hNI⟩⟩, ⟨⟨hNV1, hNV2⟩, hN1'⟩⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hN2 : 2 ≤ N := hS.two_le
  have hN1pos : 1 ≤ N := le_trans (by norm_num) hN2
  have eR := HR' f φ hLS N hNR t ht
  have eQ := HQ' f φ hLS N hNQ t ht
  have eH := HH' f φ hLS N hNH t ht
  set p := pLong β κ N with hp
  have hpN := hN1 N hN1'
  have h3 : ENNReal.ofReal (Real.exp (-((A + 1) * p))) +
      ENNReal.ofReal (Real.exp (-((A + 1) * p))) + ENNReal.ofReal (Real.exp (-((A + 1) * p))) ≤
      ENNReal.ofReal (Real.exp (-(A * p))) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-((A + 1) * p)) = Real.exp (-p) * Real.exp (-(A * p)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (3 : ℝ) * Real.exp (-p) ≤ 1 := by
      have : Real.exp (Real.log 3) ≤ Real.exp p := Real.exp_le_exp.2 hpN
      rw [Real.exp_log (by norm_num)] at this
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    rw [h1]
    nlinarith [Real.exp_pos (-(A * p)), Real.exp_pos (-p)]
  obtain ⟨G, hGm, hG⟩ := fixedCoreOrig_good_set _ eR eQ eH
  refine ⟨G, hGm.trans h3, ?_⟩
  intro Z hZ hocc
  have htl' : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N,
      (∀ i, ‖(tl t Z i).2 - (Z i).2‖ ≤ c₁ * cutoffScale β N / mLong β κ N) ∧
      IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
        (cutoffScale β N) cc (mLong β κ N) t Z (tl t Z) := htl
  obtain ⟨⟨pr1, pr2, pr3, pr4⟩, ⟨pq1, pq2⟩, ph⟩ := hG Z hZ hocc
  have hCσ : CσR ≤ max 1 |CσR| := (le_abs_self _).trans (le_max_right _ _)
  have hL0 : 0 < lScale N := fixedCore_lScale_pos hN1pos
  have hL1 : 1 ≤ lScale N := fixedCore_one_le_lScale hN1pos
  have hm0 : 0 < mLong β κ N := Real.rpow_pos_of_pos hL0 _
  have hM0 : 0 < M1Long β N := Real.rpow_pos_of_pos hL0 _
  have hε0 : 0 ≤ cutoffScale β N := fixedCoreNew_cutoffScale_nonneg β N
  have hexp : ∀ c', min cr (min cq c0h) ≤ c' →
      lScale N ^ (-c') ≤ lScale N ^ (-(min cr (min cq c0h))) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg h)
  have hy1 : 0 ≤ mLong β κ N * M1Long β N := (mul_pos hm0 hM0).le
  have hy2 : 0 ≤ mLong β κ N ^ 2 * M1Long β N / cutoffScale β N :=
    div_nonneg (mul_nonneg (sq_nonneg _) hM0.le) hε0
  have hbp : ∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
      (cutoffScale β N) (mLong β κ N) t Z i ≤
      max 1 |CσR| * lScale N ^ σ * (mLong β κ N * M1Long β N) := fun i =>
    fixedCoreNew_mono_sigma hCσ hy1 (pr4 i)
  have hSG : ShiftGood (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) β κ Cb σ
      (max 1 |CσR|) (min cr (min cq c0h)) C₁ C₂ t Z :=
    ⟨hocc, fun i => fixedCoreNew_mono_sigma hCσ hy1 (pr1 i), hbp,
      fun i => fixedCoreNew_mono_sigma hCσ hy2 (pr2 i),
      fun i => (pr3 i).trans (hexp _ (min_le_left _ _)),
      pq1.trans (mul_le_mul_of_nonneg_right (hexp _ (min_le_of_right_le (min_le_left _ _)))
        (fixedCoreNew_pLong_nonneg _ _ _)),
      pq2⟩
  have hHrow : ∀ i, ∑ k ∈ Finset.univ.erase i,
      Hker (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) N
        (bHatEnl (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb (cutoffScale β N)
          (CΛ * lScale N ^ σ) N (mLong β κ N) t) (Z i) (Z k) ≤
        lScale N ^ (-(min cr (min cq c0h))) := fun i =>
    (ph i).trans (hexp _ (min_le_of_right_le (min_le_right _ _)))
  obtain ⟨hcut, -, hη, hOccT⟩ := HV1 f φ hLS N hNV1 Kε hS.kernel t ht C₁ C₂ Z (tl t Z) hocc hbp
    (htl' t ht Z).1 (htl' t ht Z).2
  have hrel : ∀ i, (tl t Z i).1 = (Z i).1 ∧ (tl t Z i).2 = (Z i).2 +
      velocityShift (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t
        (tl t Z) i := fun i =>
    ⟨((htl' t ht Z).2 i).1, by rw [((htl' t ht Z).2 i).2, hcut, one_smul]⟩
  obtain ⟨hinv, himg⟩ := HI f φ hLS N hNI Kε hS.kernel t ht Z (tl t Z) hSG hHrow hrel hη
  refine ⟨hinv, himg, hOccT, ?_⟩
  intro hIoo Ψ hΨ
  show ∀ᶠ s in 𝓝 t, shiftCutoff (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb
    (cutoffScale β N) cc (mLong β κ N) s (Ψ (s - t) Z) = 1
  have hlt : ∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
      (cutoffScale β N) (mLong β κ N) t (Ψ (t - t) Z) i <
      2 * max 1 |CσR| * lScale N ^ σ * (mLong β κ N * M1Long β N) := by
    intro i
    rw [sub_self, hΨ.zero]
    have hpos : 0 < max 1 |CσR| * lScale N ^ σ * (mLong β κ N * M1Long β N) :=
      mul_pos (mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
        (Real.rpow_pos_of_pos hL0 _)) (mul_pos hm0 hM0)
    have := hbp i
    nlinarith
  have hall : ∀ᶠ s in 𝓝 t, ∀ i,
      (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
        (cutoffScale β N) (mLong β κ N) s (Ψ (s - t) Z) i <
        2 * max 1 |CσR| * lScale N ^ σ * (mLong β κ N * M1Long β N) :=
    Filter.eventually_all.2 fun i =>
      (fixedCore_continuousAt_bPlusRow hD hS Cb hΨ t Z i).eventually (Iio_mem_nhds (hlt i))
  filter_upwards [hall, Ioo_mem_nhds hIoo.1 hIoo.2] with s hs hsI
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsI.1.le, hsI.2.le⟩
  exact (HV2 f φ hLS N hNV2 Kε hS.kernel s hsT C₁ ((N : ℝ) / Real.log 2) (Ψ (s - t) Z)
    (tl s (Ψ (s - t) Z)) (fixedCoreOrig_occ_trivial β C₁ hN2 _) (fun i => (hs i).le)
    (htl' s hsT _).1 (htl' s hsT _).2).1

end CoulombCutoff
