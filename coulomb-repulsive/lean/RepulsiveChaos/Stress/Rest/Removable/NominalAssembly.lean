module
public import RepulsiveChaos.Stress.Rest.Removable.RemovableBudget
public import RepulsiveChaos.Stress.Rest.Removable.JumpCountNominal
public import RepulsiveChaos.Stress.Rest.Removable.RemovalExchange
public import RepulsiveChaos.Stress.Rest.Removable.Assembly

/-! # Removable work, nominal assembly (R7 nominal) with the jump hypothesis `hJ`

`nominal_removable_bound_of`: R3 nominal (RS32, from `hJ`), R4 nominal (`removal_jump_count_nominal`), R5 nominal
(`removed_value_budget_nominal`), R6 absorption and the budgets (`removable_budget_bundle`), as in `removable_work_bound_of`.
The only hypothesis is `hJ : JumpTransition sigma B`; `nominal_removable_bound` (Blocks/Rescale) and
`removable_work_bound` (Stress/Work) are to be closed by `jump_transition` from dot W1 (not written here). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open StressChord
open StressRest

/-- (R7 nominal, `_of` form) The removable work bound at the nominal scale `Tnom` with `hJ : JumpTransition sigma B`
as the only hypothesis. Copy of `removable_work_bound_of` with the nominal R3, R4, R5. -/
theorem nominal_removable_bound_of (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) (hJ : StressRest.JumpTransition sigma B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k:ℝ) ≤ Tnom →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
        |signedGrowingWork p a m (nominalRemovableTest Tnom b)| ≤ C*workScale p delta' := by
  obtain ⟨C3, hC3, hR3'⟩ := StressRest.removable_budget_form_nominal sigma B hsigma hsigma' hB hJ Cbump hbump
  obtain ⟨C4, hC4, hR4⟩ := StressRest.removal_jump_count_nominal
  obtain ⟨C5, hC5, hR5⟩ := removed_value_budget_nominal
  obtain ⟨Ks, hKs0, N₁, hbund⟩ := removable_budget_bundle D Delta sigma B delta' Cinput hDelta hD hsigma hsigma'
    hB hd' hd'' hC
  set K : ℝ := C3 * C4 * C5 with hKdef
  have hKpos : 0 < K := by rw [hKdef]; exact mul_pos (mul_pos hC3 hC4) hC5
  have hΔ : 0 < Delta := hDelta
  have hε : (0:ℝ) < 1 / (2 * K) := by positivity
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → (N:ℝ) ^ (-Delta) < 1 / (2 * K) := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-Delta) < 1 / (2 * K) :=
      (tendsto_rpow_neg_atTop hΔ).eventually (gt_mem_nhds hε)
    have hevN : ∀ᶠ N : ℕ in Filter.atTop, (N:ℝ) ^ (-Delta) < 1 / (2 * K) :=
      tendsto_natCast_atTop_atTop.eventually hev
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hevN
    exact ⟨N₂, fun N hN => hN₂ N hN⟩
  have hK0 : 0 ≤ Ks := hKs0
  refine ⟨C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1, ?_, max N₁ N₂, ?_⟩
  · have h1 : 0 ≤ C3 * (1 + Cbump) * Ks := mul_nonneg (mul_nonneg hC3.le (by linarith)) hK0
    have h2 : 0 ≤ C3 * C4 := (mul_nonneg hC3.le hC4.le)
    have h3 : 0 ≤ C3 * C4 * C5 * (1 + Cext) := mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (by linarith)
    linarith
  intro n p a hfix hN ha hprefix Tnom hpT hkT m hm hE b hb
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hlk, hBud⟩ := hbund p a hfix hN1 ha hprefix
  have hpσ : p.sigma = sigma := hfix.2.2.1
  have hpB : p.extBound = B := hfix.2.2.2
  have hpΔ : p.delta = Delta := hfix.2.1
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hTn0 : 0 < Tnom := by linarith
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hkL : (p.k:ℝ) * p.lam ≤ (p.N:ℝ) ^ (-Delta) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hkl⟩ := ha.valid
    rw [← hpΔ]
    exact hkl
  have hsmall : K * ((p.k:ℝ) * p.lam) ≤ 1 / 2 := by
    have hlt : (p.N:ℝ) ^ (-Delta) < 1 / (2 * K) := hN₂ p.N hN2
    have h1 : (p.k:ℝ) * p.lam ≤ 1 / (2 * K) := hkL.trans hlt.le
    calc K * ((p.k:ℝ) * p.lam) ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = 1 / 2 := by field_simp
  set c : ℝ := C3 * C4 * C5 * ((p.k:ℝ) * p.lam) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (mul_nonneg hk0 hlam)
  have hc12 : c ≤ 1 / 2 := by
    have : c = K * ((p.k:ℝ) * p.lam) := by rw [hcdef, hKdef]
    rw [this]; exact hsmall
  have hbm : b.m ≤ p.k := hb.1
  have hbr : ∀ α, b.removal α ∈ Icc 0 p.T := hb.2.1
  have h3 := hR3' p a hpσ hpB ha Tnom hpT hkT m hm b hb
  have h4 := hR4 p a Tnom ha hkT hpT m b hbm hbr
  have h5 := hR5 p a ha Tnom hTn0 hpT m hm b Cbump hb
  set T := |signedGrowingWork p a m (nominalRemovableTest Tnom b)| with hTdef
  set W := |signedGrowingWork p a m (nominalRemovableMajorant Tnom b)| with hWdef
  set J := ∑ α, nominalRemovalJump Tnom p a m b α with hJdef
  set Z := ∑ α, nominalRemovedValue Tnom p a m b α with hZdef
  set E := growingExterior p a m with hEdef
  set Bud := p.lam * (p.k:ℝ) ^ 2 + budgetT p a p.T + budgetW p a p.T +
      p.lam * (budgetB p a p.T + p.k * budgetE a p.T) + (excursionBudget p a p.T).toReal with hBudDef
  have hT0 : 0 ≤ T := abs_nonneg _
  have hW0 : 0 ≤ W := abs_nonneg _
  have hlam0 : 0 ≤ (p.k:ℝ) * p.lam := mul_nonneg hk0 hlam
  have h4' : J ≤ C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z) := by
    have e : C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z) =
        C4 * ((p.lam * (p.k:ℝ)^2) + p.lam * (p.k:ℝ) * Z) := by ring
    rw [e]; exact h4
  have hJ' : C3 * J ≤ C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) :=
    mul_le_mul_of_nonneg_left h4' hC3.le
  have hZ' : (p.k:ℝ) * p.lam * Z ≤ (p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W)) :=
    mul_le_mul_of_nonneg_left h5 hlam0
  have hkey : T + W ≤ C3 * (1 + Cbump) * Bud + C3 * C4 * (p.lam * (p.k:ℝ)^2) +
      c * ((p.k:ℝ) + E) + c * W := by
    have e : C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) =
        C3 * C4 * (p.lam * (p.k:ℝ)^2) + C3 * C4 * ((p.k:ℝ) * p.lam * Z) := by ring
    have e2 : C3 * C4 * ((p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W))) = c * ((p.k:ℝ) + E) + c * W := by
      rw [hcdef]; ring
    have e3 : C3 * C4 * ((p.k:ℝ) * p.lam * Z) ≤ C3 * C4 * ((p.k:ℝ) * p.lam * (C5 * ((p.k:ℝ) + E + W))) :=
      mul_le_mul_of_nonneg_left (by linarith [hZ']) (mul_nonneg hC3.le hC4.le)
    have hB3 : C3 * J ≤ C3 * (C4 * ((p.lam * (p.k:ℝ)^2) + (p.k:ℝ) * p.lam * Z)) := hJ'
    have hh : T + W ≤ C3 * (1 + Cbump) * Bud + C3 * J := h3
    linarith [hB3, e, e2, e3, hh]
  have hT_bound : T ≤ C3 * (1 + Cbump) * Bud + C3 * C4 * (p.lam * (p.k:ℝ)^2) + c * ((p.k:ℝ) + E) := by
    have hw : 0 ≤ (1 - c) * W := mul_nonneg (by linarith) hW0
    have hexp : (1 - c) * W = W - c * W := by ring
    linarith [hkey, hw, hexp]
  have hcE : c * ((p.k:ℝ) + E) ≤ C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) := by
    have hE' : (p.k:ℝ) + E ≤ (p.k:ℝ) + Cext * p.k := by linarith
    have : c * ((p.k:ℝ) + E) ≤ c * ((p.k:ℝ) + Cext * p.k) := mul_le_mul_of_nonneg_left hE' hc0
    have e5 : c * ((p.k:ℝ) + Cext * p.k) = C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) := by
      rw [hcdef]; ring
    linarith
  have hw0 : 0 ≤ workScale p delta' := le_trans (mul_nonneg hlam (sq_nonneg _)) hlk
  have hA1 : C3 * (1 + Cbump) * Bud ≤ C3 * (1 + Cbump) * (Ks * workScale p delta') :=
    mul_le_mul_of_nonneg_left hBud (mul_nonneg hC3.le (by linarith))
  have hA2 : C3 * C4 * (p.lam * (p.k:ℝ)^2) ≤ C3 * C4 * workScale p delta' :=
    mul_le_mul_of_nonneg_left hlk (mul_nonneg hC3.le hC4.le)
  have hA3 : C3 * C4 * C5 * (1 + Cext) * (p.lam * (p.k:ℝ)^2) ≤ C3 * C4 * C5 * (1 + Cext) * workScale p delta' :=
    mul_le_mul_of_nonneg_left hlk (mul_nonneg (mul_nonneg (mul_nonneg hC3.le hC4.le) hC5.le) (by linarith))
  have e6 : C3 * (1 + Cbump) * (Ks * workScale p delta') = C3 * (1 + Cbump) * Ks * workScale p delta' := by ring
  have e7 : (C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1) * workScale p delta' =
      C3 * (1 + Cbump) * Ks * workScale p delta' + C3 * C4 * workScale p delta' +
        C3 * C4 * C5 * (1 + Cext) * workScale p delta' + workScale p delta' := by ring
  have hWS : |signedGrowingWork p a m (nominalRemovableTest Tnom b)| ≤
      (C3 * (1 + Cbump) * Ks + C3 * C4 + C3 * C4 * C5 * (1 + Cext) + 1) * workScale p delta' := by
    rw [e7]
    linarith [hT_bound, hcE, hA1, hA2, hA3, e6, hw0]
  exact hWS

/-- (R7, p.T form, `_of`) `removable_work_bound` with `hJ` as the only hypothesis: the nominal bound at `Tnom = p.T`,
using `nominalRemovableTest p.T b = removableTest p b` (definitional). -/
theorem removable_work_bound_of_jump (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) (hJ : StressRest.JumpTransition sigma B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      (p.k:ℝ) ≤ p.T → prefixInput p a delta' Cinput →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
      |signedGrowingWork p a m (removableTest p b)| ≤ C*workScale p delta' := by
  obtain ⟨C, hC0, N₀, h⟩ := nominal_removable_bound_of D Delta sigma B delta' Cinput Cbump Cext hDelta hD hsigma
    hsigma' hB hd' hd'' hC hbump hext hJ
  refine ⟨C, hC0, N₀, fun p a hfix hN ha hkT hprefix m hm hE b hb => ?_⟩
  exact h p a hfix hN ha hprefix p.T le_rfl hkT m hm hE b hb

end RepulsiveChaos
end
