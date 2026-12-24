module
public import RepulsiveChaos.Blocks.Bumps.FamilyCount

/-! # Part EB (assembly): `encounter_bump_family` (EB1). -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

theorem list_sum_eq_fin_sum {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

theorem entry_time_mem (b : PhysicalBlock N) (es : List (GroupEntry N)) (hes : EntryTraceValid b es) :
    ∀ e ∈ es, e.time ∈ Icc 0 b.len := by
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 he
  exact (hes.1 l hl).1

/-- (EB1) `encounter_bump_family` (statement unchanged). -/
theorem encounter_bump_family (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ Cbump : ℝ, 0 ≤ Cbump ∧ ∀ {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)), EntryTraceValid b es →
    (∀ e ∈ es, e.time ≤ b.len) →
    ∀ p : StressParams, p.N = N → p.k = blockBudget b → p.T = b.len*bumpW b.δ N/coreRadius b.δ N →
    (blockActive b es b.len).card ≤ blockBudget b →
    ∃ bu : RemovableBumps, bu.Valid p Cbump ∧
      ∀ s ∈ Icc 0 p.T, ∀ z : Phase,
        (bumpW b.δ N)^2*nominalRemovableTest (localTime b.δ N) bu (s,z) =
          encounterBump ψ b es (coreRadius b.δ N*s/bumpW b.δ N) (coreRadius b.δ N • z.1, bumpW b.δ N • z.2) := by
  obtain ⟨Cbump, hC0, hCd, hsupp, hder⟩ := bumpPair_valid ψ hψ
  refine ⟨Cbump, hC0, ?_⟩
  intro N b es hes hall p hpN hpk hpT hcard
  rcases Nat.eq_zero_or_pos N with hN0 | hN1
  · -- `N = 0`: no encounter entries, both sides vanish
    have hnil : encList es = [] := by
      refine List.eq_nil_iff_forall_not_mem.2 (fun q hq => ?_)
      subst hN0
      exact q.2.elim0
    refine ⟨⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
    · refine ⟨Nat.zero_le _, fun i => i.elim0, fun i j _ => i.elim0, fun i => i.elim0⟩
    · intro s _ z
      have h1 : nominalRemovableTest (localTime b.δ N) ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩ (s, z) = 0 := by
        simp [nominalRemovableTest]
      rw [h1, encounterBump_eq_sum, hnil]
      simp
  · have hN : 1 ≤ N := hN1
    have hm : (encList es).length ≤ p.k := by
      rw [hpk]
      exact (encList_length_le b es hes hall).trans hcard
    obtain ⟨hW, hH⟩ := bump_scales_pos b hN
    have hcore : 0 < coreRadius b.δ N := by
      unfold coreRadius
      have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
      exact Real.rpow_pos_of_pos (by linarith) _
    refine ⟨{ m := (encList es).length,
              center := fun a => encCenter b ((encList es)[a]).2,
              removal := fun a => bumpW b.δ N * ((encList es)[a]).1.time / coreRadius b.δ N,
              bump := fun _ => bumpPair ψ }, ?_, ?_⟩
    · refine ⟨hm, ?_, ?_, ?_⟩
      · intro a
        have hmem : ((encList es)[a]).1 ∈ es := (mem_encList.1 (List.getElem_mem _)).1
        have ht := entry_time_mem b es hes _ hmem
        refine ⟨div_nonneg (mul_nonneg hW.le ht.1) hcore.le, ?_⟩
        rw [hpT]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left ht.2 hW.le).trans_eq (mul_comm _ _)) hcore.le
      · intro a a' hne
        have hne' : a.1 ≠ a'.1 := fun h => hne (Fin.ext h)
        have hnot := encList_not_sameGroup b es hes a.1 a'.1 a.2 a'.2 hne'
        exact encCenter_separated b hN _ _ hnot
      · intro a
        exact ⟨hCd, fun z hz => hsupp z hz, fun z j hj => hder z j hj⟩
    · intro s _ z
      rw [encounterBump_eq_sum, list_sum_eq_fin_sum]
      congr 1
      simp only [nominalRemovableTest]
      apply Finset.sum_congr rfl
      intro a _
      have key := bumpAt_stress ψ b hN ((encList es)[a]).2 s z ((encList es)[a]).1.time
      by_cases h : s < bumpW b.δ N * ((encList es)[a]).1.time / coreRadius b.δ N
      · rw [if_pos h, if_pos (key.2.mpr h), key.1]
      · rw [if_neg h, if_neg (fun h' => h (key.2.mp h'))]

end RepulsiveChaos.BlockTestSplit
