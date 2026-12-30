module

public import ChaosF.Final.Proofs.WpoK
public import ChaosF.Final.Proofs.WpoL
public import ChaosF.Final.Proofs.WpoA
public import ChaosF.Final.Proofs.WeaMain
public import ChaosF.Final.Proofs.WeaInt5

/-! # Job WPO, step M: the weak work bound from the work bound of a smooth potential

`wpo_weak_of_pot`: `WorkPot` (the work bound for every potential `h` with `s = ∇_v h` of class `PotData`) implies
`WeakWorkStmt` (the work bound for the `WeakTest` class), by mollifying the test `φ` with `η` of radius `δ`,
`δ = 1/(C_N T + 1)`: the mollified test has `PotData` (`wpo_pot`), and `|∫_0^t weaQ φ| ≤ |∫_0^t weaQ φ^δ| + C_N δ t`
(`wpo_Q_close`, `wpo_int`, `wea_int`). The bad set is contained in the bad set of `WorkPot` and the complement of the good
set, which is `productLaw`-null (`wea_null`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The work bound of a potential implies the weak work bound (`WeakWorkStmtG`), for the data of a class `Cls`. -/
theorem wpo_weak_of_potG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hT : 0 < T) (hpad : 0 < pad) (hK : 0 < K₀)
    (h : ∀ Cs, 0 < Cs → WorkPotG ζ β T pad Cls Cs) : WeakWorkStmtG ζ β T pad K₀ Cls := by
  obtain ⟨Cs, hCs, hpot⟩ := wpo_pot T pad K₀ hK
  obtain ⟨Cw, C, c, hCw, hC1, hc1, hW⟩ := h Cs hCs
  refine ⟨Cw + 1, C, c, by linarith, hC1, hc1, ?_⟩
  intro f hf φ hφ N hN
  have hb : BaseData T pad C₀ c₀ f := hCls f hf
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 1 ≤ N := by omega
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  -- the closeness constant `C_N` and the radius `δ`
  obtain ⟨Cq, hCqdef⟩ : ∃ Cq : ℝ, Cq = 16 * (N : ℝ) * (coreRadius β N) ^ (-2 : ℝ) * ‖wpoRestrL‖ * K₀ :=
    ⟨_, rfl⟩
  have hCq0 : 0 ≤ Cq := by
    rw [hCqdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      (Real.rpow_nonneg hε.le _)) (by positivity)) hK.le
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (Cq * T + 1) := ⟨_, rfl⟩
  have hpos : 0 < Cq * T + 1 := by linarith [mul_nonneg hCq0 hT.le]
  have hδpos : 0 < δ := by rw [hδdef]; exact div_pos one_pos hpos
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact (div_le_one hpos).2 (by linarith [mul_nonneg hCq0 hT.le])
  have hCδT : Cq * δ * T ≤ 1 := by
    have e : Cq * δ * T = (Cq * T) / (Cq * T + 1) := by rw [hδdef]; ring
    rw [e, div_le_one hpos]
    linarith
  -- the mollifier and the mollified potential
  obtain ⟨η, hη, hηc, hη0, hint, hsupp⟩ := wpo_eta hδpos
  have hpd := hpot φ hφ δ hδpos hδ1 η hη hη0 hint hsupp
  have hB := hW f hf (fun t => wpo_mol (φ t) η) (velocityGrad (fun t => wpo_mol (φ t) η)) hpd N hN
  -- the bad set is contained in the bad set of `WorkPot` and the complement of the good set
  have hsub : {Z₀ : Config N | ¬ WeakWorkGood ζ β T (Cw + 1) f φ Z₀} ⊆
      {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS (velocityGrad (fun t => wpo_mol (φ t) η)) f
            (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤ Cw * likelihoodScale N} ∪
        {Z : Config N | Z ∉ goodInitial ζ β} := by
    intro Z hZ
    by_cases hg : Z ∈ goodInitial ζ β
    · left
      intro hall
      apply hZ
      unfold WeakWorkGood
      intro t ht
      have ht0 : (0 : ℝ) ≤ t := ht.1
      have hsubI : uIcc (0 : ℝ) t ⊆ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.2 hT.le) ht
      have hsubU : uIoc (0 : ℝ) t ⊆ Icc 0 T := by
        rw [uIoc_of_le ht0]
        intro x hx
        exact ⟨hx.1.le, hx.2.trans ht.2⟩
      -- the work bound of the mollified test
      have hmemU : ∀ u ∈ Icc (0 : ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
        ⟨by linarith [hu.1, hpad], by linarith [hu.2, hpad]⟩
      have hEq : EqOn (fun u => scoreSumS (velocityGrad (fun t => wpo_mol (φ t) η)) f
          (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z))
          (fun u => weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)) (uIcc 0 t) := by
        intro u hu
        exact wpo_scoreSumS_eq ζ β u (fun z => (hb.positive u (hmemU u (hsubI hu)) z).le)
          (wea_slice_cont hb (hmemU u (hsubI hu))).measurable (particleFlow ζ β u Z)
      have hI1 := (wea_int ζ hζ β hβ T pad C₀ c₀ K₀ hT hpad hK f φ hb hφ hN Z hg t ht).1
      have hI2 : IntervalIntegrable (fun u => weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z))
          volume 0 t := by
        have hI := wpo_int hb hpd.toVelData ζ hζ β hN1 Z hg ht
        exact hI.congr (hEq.mono uIoc_subset_uIcc)
      -- the integrals
      have hsplit : (∫ u in (0 : ℝ)..t, weaQ ζ β f φ u (particleFlow ζ β u Z)) =
          (∫ u in (0 : ℝ)..t, weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)) +
          (∫ u in (0 : ℝ)..t, (weaQ ζ β f φ u (particleFlow ζ β u Z) -
            weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z))) := by
        rw [← intervalIntegral.integral_add hI2 (hI1.sub hI2)]
        congr 1
        funext u
        ring
      have hbad : |∫ u in (0 : ℝ)..t, weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)| ≤
          Cw * likelihoodScale N := by
        have h := hall t ht
        rwa [intervalIntegral.integral_congr hEq] at h
      have hclose : ‖∫ u in (0 : ℝ)..t, (weaQ ζ β f φ u (particleFlow ζ β u Z) -
            weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z))‖ ≤ Cq * δ * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have huI := hsubU hu
        have hq := wpo_Q_close ζ hζ β hb hφ hN1 hη hηc hη0 hint hδpos.le hsupp huI (particleFlow ζ β u Z)
        have hq' : ‖weaQ ζ β f φ u (particleFlow ζ β u Z) -
            weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)‖ ≤ Cq * δ := by
          rw [Real.norm_eq_abs, abs_sub_comm, hCqdef]
          exact hq
        exact hq'
      have hp1 : 1 ≤ likelihoodScale N := by
        unfold likelihoodScale
        exact Real.one_le_rpow (by exact_mod_cast hN1) (by unfold eta; norm_num)
      have hdiff : |∫ u in (0 : ℝ)..t, (weaQ ζ β f φ u (particleFlow ζ β u Z) -
            weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z))| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        refine hclose.trans ?_
        rw [sub_zero, abs_of_nonneg ht0]
        have h1 : Cq * δ * t ≤ Cq * δ * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCq0 hδpos.le)
        linarith
      have hsum : (Cw + 1) * likelihoodScale N = Cw * likelihoodScale N + likelihoodScale N := by ring
      rw [hsplit, hsum]
      calc |(∫ u in (0 : ℝ)..t, weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)) +
            (∫ u in (0 : ℝ)..t, (weaQ ζ β f φ u (particleFlow ζ β u Z) -
              weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)))|
          ≤ |∫ u in (0 : ℝ)..t, weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z)| +
            |∫ u in (0 : ℝ)..t, (weaQ ζ β f φ u (particleFlow ζ β u Z) -
              weaQ ζ β f (fun t => wpo_mol (φ t) η) u (particleFlow ζ β u Z))| := abs_add_le _ _
        _ ≤ Cw * likelihoodScale N + likelihoodScale N := add_le_add hbad (hdiff.trans hp1)
    · right
      exact hg
  calc (productLaw f 0 N) {Z₀ : Config N | ¬ WeakWorkGood ζ β T (Cw + 1) f φ Z₀}
      ≤ (productLaw f 0 N) ({Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS (velocityGrad (fun t => wpo_mol (φ t) η)) f
            (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤ Cw * likelihoodScale N} ∪
        {Z : Config N | Z ∉ goodInitial ζ β}) := measure_mono hsub
    _ ≤ (productLaw f 0 N) {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS (velocityGrad (fun t => wpo_mol (φ t) η)) f
            (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤ Cw * likelihoodScale N} +
        (productLaw f 0 N) {Z : Config N | Z ∉ goodInitial ζ β} := measure_union_le _ _
    _ = (productLaw f 0 N) {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS (velocityGrad (fun t => wpo_mol (φ t) η)) f
            (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤ Cw * likelihoodScale N} := by
        rw [wea_null ζ hζ β T pad C₀ c₀ f hb N hN, add_zero]
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := hB


/-- The work bound of a potential implies the weak work bound (`WeakWorkStmt`). -/
theorem wpo_weak_of_pot (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K₀)
    (h : ∀ Cs, 0 < Cs → WorkPot ζ β T pad C₀ c₀ Cs) : WeakWorkStmt ζ β T pad C₀ c₀ K₀ :=
  wpo_weak_of_potG ζ hζ β hβ T pad C₀ c₀ K₀ (fun f => ChaosData T pad C₀ c₀ f) (fun f h => h.toBaseData)
    hT hpad hK h

end ChaosF.Proofs
