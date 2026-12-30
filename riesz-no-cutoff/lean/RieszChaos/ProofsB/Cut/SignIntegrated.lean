module

public import RieszChaos.ProofsB.Cut.SignInput
public import RieszChaos.ProofsB.Cut.SignTime

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

noncomputable def cut_sign_piece {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) {N : ℕ} (b : SignBlock N) (w : ℝ → ℝ) (s : ℝ) (Z : Config N) :=
  ∫ t in Ioc 0 (signH row N), w t * SignBlock.value row χ flow n b s t Z

/-- Conditional sign estimate for the time-integrated pieces. The factor
h^r from the cube cancels the factor in the fixed-time sign estimate. -/
theorem cut_sign_integrated_conditional (hsg : cut_sign_input) {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (χ : ℝ → ℝ) (hχ : SmoothCutoff χ)
    (r : ℕ) (hr : r ≤ 64) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
      ∀ (flow : IndependentVlasovFlow α T f)
        (KΘ : ℝ → ℝ) (NΘ : ℝ → ℕ) (η : ℝ), 0 < η →
        ∃ (C : ℝ) (N₁ : ℕ), 0 ≤ C ∧
        ∀ N ≥ N₁, ∀ blocks : Fin r → SignBlock N,
          SignBlocksDisjoint blocks →
          (∀ e, (blocks e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (blocks e) zi zk| ≤
              KΘ η' * (N : ℝ) ^ η' *
                (if (blocks e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : Fin r → ℝ → ℝ,
          (∀ i, ∀ t ∈ Icc 0 (signH row N), |w i t| ≤ 1) →
          Integrable (fun q : Config N × (Fin r → ℝ) =>
            ∏ i, w i (q.2 i) * SignBlock.value row χ flow n (blocks i) s (q.2 i) q.1)
            ((productLaw f s N).prod (cut_timeLaw (signH row N) r)) →
          Integrable (fun Z => ∏ i, cut_sign_piece row χ flow n (blocks i) (w i) s Z)
            (productLaw f s N) ∧
          |∫ Z : Config N, (∏ i, cut_sign_piece row χ flow n (blocks i) (w i) s Z)
            ∂(productLaw f s N)| ≤ C * (N : ℝ)^η * signM row N ^ signTripleCount blocks *
              (signRstar row N ^ (2 + (row.d : ℝ))) ^ r := by
  obtain ⟨n₀,hn₀,h⟩ := hsg hα hf row hrow hd χ hχ r hr
  refine ⟨n₀,hn₀,?_⟩
  intro n hn flow KΘ NΘ η hη
  obtain ⟨C,N₁,hC,H⟩ := h n hn flow KΘ NΘ η hη
  refine ⟨C, max N₁ 1, hC, ?_⟩
  intro N hN blocks hdis hv hm s hs w hw hi
  have hh : 0 < signH row N := lengthScale_pos row.h ((le_max_right _ _).trans hN)
  let : SFinite (productLaw f s N) := by unfold productLaw productMeasure; infer_instance
  have ht := H N ((le_max_left _ _).trans hN) blocks hdis hv hm s hs
  obtain ⟨hint,hb⟩ := cut_sign_time_conditional (μ := productLaw f s N) hh.le
    (fun i => SignBlock.value row χ flow n (blocks i) s) w hw hi
    (fun u hu => (ht u hu).2)
  refine ⟨hint,hb.trans_eq ?_⟩
  rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hh.ne']

end RieszChaos.ProofsB
