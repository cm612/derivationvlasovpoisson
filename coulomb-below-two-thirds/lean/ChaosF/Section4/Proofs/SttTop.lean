module

public import ChaosF.Section4.Proofs.SttDefs
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.FrameNearTested
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.PriceTimesImpulse

/-! # `signed_to_triple`: the assembly from the pieces of `SttDefs.lean` -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S4 Filter

/-- Two pieces give the piece of the sum of their absolute values: the pruned lists are intersected. -/
theorem stt_piece_add {χ : ℝ → ℝ} {T pad Cf cf : ℝ} {r : RunConst} {f g : stt_Term}
    (hf : stt_Piece χ T pad Cf cf r f) (hg : stt_Piece χ T pad Cf cf r g) :
    stt_Piece χ T pad Cf cf r (fun N E Z I back S => |f N E Z I back S| + |g N E Z I back S|) := by
  intro a ha Cl ml m₁
  obtain ⟨C₁, hC₁, k₁, mt₁, h₁⟩ := hf (a + 1) (by linarith) Cl ml m₁
  obtain ⟨C₂, hC₂, k₂, mt₂, h₂⟩ := hg (a + 1) (by linarith) Cl ml m₁
  refine ⟨C₁ + C₂, by linarith, max k₁ k₂, max mt₁ mt₂ + 1, fun C' m' => ?_⟩
  obtain ⟨c₁, hc₁, n₁, h₁⟩ := h₁ C' m'
  obtain ⟨c₂, hc₂, n₂, h₂⟩ := h₂ C' m'
  set c := min c₁ c₂ / 2 with hc
  have hc0 : 0 < c := by
    have := lt_min hc₁ hc₂
    positivity
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hc0).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2)
  refine ⟨c, hc0, n₁ + n₂ + n₃ + 2, fun E hE hET N hN hN2 => ?_⟩
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have h := tested_and_proof hN2 (a := a) (a' := a + 1) le_rfl (h₁ E hE hET N (by omega) hN2) (h₂ E hE hET N (by omega) hN2) hp
  refine frame_tested_map h (fun te _ Z _ hAll => ?_)
  intro R hR j hj I S₀ S hl
  obtain ⟨S₁, hs₁, hl₁, hb₁⟩ := hAll.1 R hR j hj S₀ S hl
  obtain ⟨S₂, hs₂, hl₂, hb₂⟩ := hAll.2 R hR j hj S₀ S hl
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  have hP : 0 ≤ I.P := by
    change 0 ≤ likelihoodScale N + ((I.touched Z).card : ℝ)
    positivity
  refine ⟨S₁ ∩ S₂, inter_subset_left.trans hs₁, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    exact subset_inter (hl₁.closed i (mem_inter.mp hi).1) (hl₂.closed i (mem_inter.mp hi).2)
  · exact hl₁.avoid.mono_left inter_subset_left
  · exact fun i hi => hl₁.bounded i (mem_inter.mp hi).1
  · exact fun i hi => hl₁.speed i (mem_inter.mp hi).1
  · have hcard : (((S₁ ∩ S₂)ᶜ).card : ℝ) ≤ (S₁ᶜ.card : ℝ) + S₂ᶜ.card := by
      have : (S₁ ∩ S₂)ᶜ = S₁ᶜ ∪ S₂ᶜ := by ext i; simp
      rw [this]
      exact_mod_cast card_union_le S₁ᶜ S₂ᶜ
    have h1 := hl₁.missing
    have h2 := hl₂.missing
    have h3 : C₁ * logScale N ^ k₁ ≤ C₁ * logScale N ^ max k₁ k₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left _ _)) hC₁.le
    have h4 : C₂ * logScale N ^ k₂ ≤ C₂ * logScale N ^ max k₁ k₂ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right _ _)) hC₂.le
    refine hcard.trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_right h3 hP))
      (h2.trans (mul_le_mul_of_nonneg_right h4 hP))).trans_eq (by ring))
  · intro back S' hS' hlist
    have e1 := hb₁ back S' (hS'.trans inter_subset_left) hlist
    have e2 := hb₂ back S' (hS'.trans inter_subset_right) hlist
    have h0 : 0 ≤ likelihoodScale N * scH N := by
      have : 0 ≤ scH N := by unfold scH powScale; positivity
      exact mul_nonneg (by linarith) this
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine (add_le_add e1 e2).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have hm : ∀ d : ℝ, min c₁ c₂ ≤ d → (N:ℝ) ^ (-d) ≤ (N:ℝ) ^ (-(min c₁ c₂)) := fun d hd =>
      Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hd)
    have h2 : (2:ℝ) ≤ (N:ℝ) ^ c := hn₃ N (by omega)
    have h3 : (N:ℝ) ^ (-(min c₁ c₂)) = (N:ℝ) ^ (-c) * (N:ℝ) ^ (-c) := by
      rw [← Real.rpow_add hn]; congr 1; rw [hc]; ring
    have h4 : (N:ℝ) ^ (-c) * (N:ℝ) ^ c = 1 := by
      rw [← Real.rpow_add hn]; norm_num
    have h5 : 2 * (N:ℝ) ^ (-c) ≤ 1 := by
      rw [← h4, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ (N:ℝ) ^ (-c) by positivity)
    rw [one_mul, mul_assoc] at h6
    linarith [hm c₁ (min_le_left _ _), hm c₂ (min_le_right _ _)]

/-- **`signed_to_triple`** from the pieces. -/
theorem stt_assembly (χ : ℝ → ℝ) (_hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (_hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ)
    (hId : stt_Identity χ pad Cf cf) (hLin : stt_LinPiece χ T pad Cf cf r) (hMean : stt_MeanPiece χ T pad Cf cf r)
    (hSrc : stt_SrcPiece χ T pad Cf cf r) (hInn : stt_InnPiece χ T pad Cf cf r) (hExt : stt_ExtPiece χ T pad Cf cf r) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |I.signedWork E Z (nearK E χ N) back S' - I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S'| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun _ _ => ⟨1, one_pos, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  have hAll := stt_piece_add (stt_piece_add (stt_piece_add (stt_piece_add hLin hSrc) hInn) hExt) hMean
  obtain ⟨C, hC, m, mt, h⟩ := hAll a ha Cl ml m₁
  refine ⟨C, hC, m, m₁, mt, fun C' m' => ?_⟩
  obtain ⟨c, hc, n₁, h⟩ := h C' m'
  obtain ⟨n₂, hpart⟩ := partition_lengths_proof T hT
  refine ⟨c, hc, n₁ + n₂ + 2, fun E hE hET N hN hN2 => ?_⟩
  refine frame_tested_map (h E hE hET N (by omega) hN2) (fun te hte' Z hZ hB => ?_)
  have hte : te ∈ obsMesh T N := hET ▸ hte'
  intro R hR j hj I S₀ S hl
  obtain ⟨S₁, hS₁, hlist, hb⟩ := hB R hR j hj S₀ S hl
  refine ⟨S₁, hS₁, hlist, fun back S' hS' hlist' => ?_⟩
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte)
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.start
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.order
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.stop
    · simpa only [I, Run.inner, Run.bare, fdiffCanon, hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hIh : 0 < I.h := by change 0 < scH N; unfold scH powScale; positivity
  obtain ⟨hε, _, _⟩ := price_core_range E hE hN2
  have hid := hId N E hE I ht' hIh hN2 hε Z hZ back S'
  refine le_trans ?_ (le_trans (le_abs_self _) (hb back S' hS' hlist'))
  change |stt_tAll χ N E Z I back S'| ≤ _
  rw [hid]
  have h0 (x y : ℝ) : 0 ≤ |x| + |y| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 (x y z : ℝ) : 0 ≤ |x| + |y| + |z| := add_nonneg (h0 x y) (abs_nonneg _)
  have h2 (x y z w : ℝ) : 0 ≤ |x| + |y| + |z| + |w| := add_nonneg (h1 x y z) (abs_nonneg _)
  dsimp only
  rw [abs_of_nonneg (h0 (stt_tLin χ N E Z I back S') (stt_tSrc χ N E Z I back S')),
    abs_of_nonneg (h1 _ _ _), abs_of_nonneg (h2 _ _ _ _)]
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact abs_add_le _ _

end ChaosF.Proofs
