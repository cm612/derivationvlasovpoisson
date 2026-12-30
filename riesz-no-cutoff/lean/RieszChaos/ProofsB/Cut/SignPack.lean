module

public import RieszChaos.ProofsB.Cut.PackNormalized
public import RieszChaos.ProofsB.Cut.SignIntegrated

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

/-- The disjoint contribution of a family of pair or triple blocks. -/
noncomputable def cut_disjoint_sum {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f)
    (n r : ℕ) {N : ℕ} {ι : Type*} [Fintype ι] (b : ι → SignBlock N)
    (w : ι → ℝ → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  cut_pack (fun e => (N:ℝ)⁻¹ * cut_sign_piece row χ flow n (b e) (w e) s Z)
    (fun e => (b e).indices) r Finset.univ

/-- Conditional E7b, with arbitrary deterministic time gates of norm at most
one. Take K=N for pairs or K=N² for triples. -/
theorem cut_sign_pack_conditional (hsg : cut_sign_input) {α T : ℝ} {f : ℝ → Phase → ℝ}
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
        ∀ N ≥ N₁, ∀ (ι : Type*) [Fintype ι] (K : ℝ), (Fintype.card ι : ℝ) ≤ K * N →
        ∀ (b : ι → SignBlock N) (tr : Bool), (∀ e, (b e).isTriple = tr) →
          (∀ e, (b e).valid) →
          (∀ e, ∀ η' > 0, NΘ η' ≤ N → ∀ zi zk : Phase,
            |SignBlock.multiplier (b e) zi zk| ≤ KΘ η' * (N : ℝ) ^ η' *
              (if (b e).isTriple then switchS row N zi zk else 1)) →
          ∀ s ∈ Icc (0:ℝ) T, ∀ w : ι → ℝ → ℝ,
          (∀ e, ∀ t ∈ Icc 0 (signH row N), |w e t| ≤ 1) →
          (∀ g : Fin r → ι, SignBlocksDisjoint (b ∘ g) →
            Integrable (fun q : Config N × (Fin r → ℝ) =>
              ∏ i, w (g i) (q.2 i) * SignBlock.value row χ flow n (b (g i)) s (q.2 i) q.1)
              ((productLaw f s N).prod (cut_timeLaw (signH row N) r))) →
          Integrable (cut_disjoint_sum row χ flow n r b w s) (productLaw f s N) ∧
          |∫ Z, cut_disjoint_sum row χ flow n r b w s Z ∂(productLaw f s N)| ≤
            C * (N:ℝ)^η * (K * ((if tr then signM row N else 1) *
              signRstar row N ^ (2 + (row.d : ℝ)))) ^ r := by
  obtain ⟨n₀,hn₀,h⟩ := cut_sign_integrated_conditional hsg hα hf row hrow hd χ hχ r hr
  refine ⟨n₀,hn₀,?_⟩
  intro n hn flow KΘ NΘ η hη
  obtain ⟨C,N₁,hC,H⟩ := h n hn flow KΘ NΘ η hη
  refine ⟨C, max N₁ 1, hC, ?_⟩
  intro N hN ι _ K hcard b tr he hv hm s hs w hw hi
  have hn' := (le_max_right _ _).trans hN
  have hrp : 0 < signRstar row N := lengthScale_pos row.Rstar hn'
  have hm' : 0 < signM row N :=
    mul_pos (lengthScale_pos row.m hn') (pow_pos (lengthScale_pos row.b hn') _)
  refine cut_pack_normalized (r := r) (μ := productLaw f s N)
    (C := C * (N:ℝ)^η) (D := (if tr then signM row N else 1) *
      signRstar row N ^ (2 + (row.d : ℝ))) hn'
    (fun e => cut_sign_piece row χ flow n (b e) (w e) s)
    (fun e => (b e).indices) (by positivity) (by split <;> positivity) hcard ?_
  intro g hg
  have hg' : SignBlocksDisjoint (b ∘ g) := hg
  have hbound := H N ((le_max_left _ _).trans hN) (b ∘ g) hg'
    (fun i => hv (g i)) (fun i => hm (g i)) s hs (w ∘ g)
    (fun i => hw (g i)) (hi g hg')
  refine ⟨hbound.1,hbound.2.trans_eq ?_⟩
  cases tr <;> simp [signTripleCount, he, mul_pow, mul_assoc]

end RieszChaos.ProofsB
