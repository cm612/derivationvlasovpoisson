module

public import RieszChaos.ProofsB.Cut.PairSizeCount
public import RieszChaos.ProofsB.Cut.SignIntegrated

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The plain or tapered time weight for the uncut pair primitives. -/
noncomputable def cut_pair_time_weight (tapered : Bool) (h t : ℝ) : ℝ :=
  if tapered then 1 - t / h else 1

/-- The disjoint-pair input for the uncut pair-size estimate, conditional on
the exact sign bound and joint integrability on the time square. The same
constant works for the plain and tapered primitives. -/
theorem cut_sign_pair_size_conditional (hsg : cut_sign_input)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ n ≥ n₀, ∀ flow : IndependentVlasovFlow α T f, ∀ (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧ ∀ N ≥ N₁,
          ∀ i j k l : Fin N, i < j → k < l → cut_pair_disjoint (i,j) (k,l) →
          ∀ s ∈ Icc (0 : ℝ) T, ∀ tapered : Bool,
            let h := signH row N
            let w := cut_pair_time_weight tapered h
            let L := predictionL row χ flow n s
            Integrable (fun q : Config N × (Fin 2 → ℝ) =>
              (w (q.2 0) * L i j (q.2 0) q.1) * (w (q.2 1) * L k l (q.2 1) q.1))
              ((productLaw f s N).prod (cut_timeLaw h 2)) →
            let P := fun a b z => ∫ t in (0 : ℝ)..h, w t * L a b t z
            Integrable (fun z => P i j z * P k l z) (productLaw f s N) ∧
              |∫ z, P i j z * P k l z ∂(productLaw f s N)| ≤
                C * (N : ℝ)^η * (signRstar row N ^ (2 + (row.d : ℝ)))^2 := by
  obtain ⟨n₀, hn₀, H⟩ := cut_sign_integrated_conditional hsg hα hf row hrow hd χ hχ
    2 (by norm_num)
  refine ⟨n₀, hn₀, ?_⟩
  intro n hn flow η hη
  obtain ⟨C, N₁, hC, h⟩ := H n hn flow (fun _ => 1) (fun _ => 1) η hη
  refine ⟨C, max N₁ 1, hC, ?_⟩
  intro N hN i j k l hij hkl hdis s hs tapered
  dsimp only
  intro hint
  let b : Fin 2 → SignBlock N := ![.pair i j hij.ne, .pair k l hkl.ne]
  let w := cut_pair_time_weight tapered (signH row N)
  have hh : 0 < signH row N := lengthScale_pos row.h ((le_max_right _ _).trans hN)
  have hdis' : SignBlocksDisjoint b := by
    intro a a' haa'
    fin_cases a <;> fin_cases a'
    · exact (haa' rfl).elim
    · exact (cut_pair_disjoint_iff (i,j) (k,l)).mp hdis
    · exact ((cut_pair_disjoint_iff (i,j) (k,l)).mp hdis).symm
    · exact (haa' rfl).elim
  have hv : ∀ e, (b e).valid := by
    intro e
    fin_cases e <;> trivial
  have hm : ∀ e : Fin 2, ∀ η' > (0 : ℝ), 1 ≤ N → ∀ zi zk : Phase,
      |SignBlock.multiplier (b e) zi zk| ≤
        1 * (N : ℝ)^η' * (if (b e).isTriple then switchS row N zi zk else 1) := by
    intro e η' hη' hN' zi zk
    have hpow := Real.one_le_rpow (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN') hη'.le
    fin_cases e <;> simpa [b, SignBlock.multiplier, SignBlock.isTriple] using hpow
  have hw (e : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 (signH row N)) : |w t| ≤ 1 := by
    cases tapered
    · simp [w, cut_pair_time_weight]
    · have ht₀ := div_nonneg ht.1 hh.le
      have ht₁ := (div_le_one hh).mpr ht.2
      simp only [w, cut_pair_time_weight, ite_true]
      rw [abs_of_nonneg (sub_nonneg.mpr ht₁)]
      linarith
  have hcount : signTripleCount b = 0 := by
    simp [signTripleCount, b, SignBlock.isTriple]
  have hinput : Integrable (fun q : Config N × (Fin 2 → ℝ) =>
      ∏ e, w (q.2 e) * SignBlock.value row χ flow n (b e) s (q.2 e) q.1)
      ((productLaw f s N).prod (cut_timeLaw (signH row N) 2)) := by
    simpa [Fin.prod_univ_two, b, SignBlock.value, w] using hint
  have hresult := h N ((le_max_left _ _).trans hN) b hdis' hv hm s hs (fun _ => w) hw hinput
  simpa [Fin.prod_univ_two, cut_sign_piece, b, SignBlock.value, hcount, w,
    intervalIntegral.integral_of_le hh.le] using hresult

end RieszChaos.ProofsB
