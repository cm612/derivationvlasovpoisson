module
public import RepulsiveChaos.Long.Affine.Sums
public import RepulsiveChaos.Long.Group.Centres

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- A group whose interior contains `u` has its cell within a fixed window of the cell of `u`
at its scale (the base lies within `3U` of the cell midpoint). -/
theorem group_cell_window {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (j : ℤ) (u : ℝ) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) (hKs : K.scale = j)
    (hu : u ∈ groupInterior p a H s fam K) :
    ⌊u / cellLength (heightUnit j)⌋ - 38401 ≤ K.cell ∧
      K.cell ≤ ⌊u / cellLength (heightUnit j)⌋ + 38400 := by
  obtain ⟨-, hlo1, hhi1, hlo2, hhi2, -⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  obtain ⟨hu1, hu2⟩ := hu
  have hL2 : 0 ≤ (logScale p.N)^2 := sq_nonneg _
  have hlo : groupLo p a H s fam K ≤ u := by linarith
  have hhi : u ≤ groupHi p a H s fam K := by linarith
  have hU : heightUnit K.scale = heightUnit j := by rw [hKs]
  rw [hU] at hlo1 hhi1 hlo2 hhi2
  set U := heightUnit j with hUdef
  have hUpos : 0 < U := by rw [hUdef]; unfold heightUnit; positivity
  set c := K.cell with hc
  set k := cellLength U with hkdef
  have hk : k = U / 12800 := by rw [hkdef]; unfold cellLength longTheta; ring
  have hkpos : 0 < k := by rw [hk]; positivity
  have hmid : longCellMid U c = ((c:ℝ) + 1/2) * k := by
    unfold longCellMid; rw [hkdef]
  rw [hmid] at hlo2 hhi2
  have h38 : 38400 * k = 3 * U := by rw [hk]; ring
  set x := u / k with hx
  have hxlo : (c:ℝ) + 1/2 - 38400 ≤ x := by
    rw [hx, le_div_iff₀ hkpos]
    have : ((c:ℝ) + 1/2 - 38400) * k = ((c:ℝ) + 1/2) * k - 38400 * k := by ring
    linarith
  have hxhi : x ≤ (c:ℝ) + 1/2 + 38400 := by
    rw [hx, div_le_iff₀ hkpos]
    have : ((c:ℝ) + 1/2 + 38400) * k = ((c:ℝ) + 1/2) * k + 38400 * k := by ring
    linarith
  have hfl := Int.floor_le x
  have hfl' := Int.lt_floor_add_one x
  constructor
  · have h1 : ((⌊x⌋ - 38401 : ℤ) : ℝ) ≤ (c:ℝ) := by push_cast; linarith
    exact_mod_cast h1
  · have h1 : (c:ℝ) < ((⌊x⌋ + 38400 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : c < ⌊x⌋ + 38400 + 1 := by exact_mod_cast h1
    omega

/-- AC3: at most a bounded number of groups of one scale carry a given label and contain a
given time in their interior. -/
theorem group_time_overlap (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ (j : ℤ) (u : ℝ) (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale = j ∧ i ∈ groupLabels p a H s fam K ∧ u ∈ groupInterior p a H s fam K)).card : ℝ) ≤ C := by
  obtain ⟨C, hC, N₀, hov⟩ := group_overlap_assembly D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨C * 76802, mul_pos hC (by norm_num), N₀, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam j u i
  have hL' := hL
  unfold LongData at hL'
  obtain ⟨hsd, -, hspeed, hs0, -, -⟩ := hL'
  set A : ℤ := ⌊u / cellLength (heightUnit j)⌋ - 38401 with hA
  set B : ℤ := ⌊u / cellLength (heightUnit j)⌋ + 38400 with hB'
  have hcard : (Finset.Icc A B).card = 76802 := by
    rw [Int.card_Icc]; omega
  have hsub : (((groupKeys p a H s fam).filter (fun K =>
        K.scale = j ∧ i ∈ groupLabels p a H s fam K ∧ u ∈ groupInterior p a H s fam K)) ⊆
      (Finset.Icc A B).biUnion (fun c => (groupKeys p a H s fam).filter (fun K =>
        K.scale = j ∧ K.cell = c ∧ i ∈ groupLabels p a H s fam K))) := by
    intro K hK
    obtain ⟨hKk, hKs, hKi, hKu⟩ := Finset.mem_filter.mp hK
    rw [Finset.mem_biUnion]
    refine ⟨K.cell, ?_, Finset.mem_filter.mpr ⟨hKk, hKs, rfl, hKi⟩⟩
    rw [Finset.mem_Icc]
    exact group_cell_window p a hsd H s rho hspeed hs0 fam hfam j u K hKk hKs hKu
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
  refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
  push_cast
  refine (Finset.sum_le_sum fun c _ => hov p a hfix hN full H s rho hL fam hfam j c i).trans_eq ?_
  rw [Finset.sum_const, hcard, nsmul_eq_mul]
  ring

end RepulsiveChaos
