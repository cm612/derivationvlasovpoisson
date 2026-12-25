module

public import ChaosF.Section7.Proofs.OutLongData
public import ChaosF.Section7.Proofs.OutLongSmall
public import ChaosF.Section5.Proofs.MidDyadicCount

/-! # Passing the launch tests to a common allowance -/

@[expose] public section
namespace ChaosF.Proofs

open Set S7 Finset Classical

theorem out_long_on_mono {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (b : Bool)
    (z : Config N) {pad Cf cf B B' Λ Λ' : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hN : 2 ≤ N) (hh : 0 < I.h) (hB : B ≤ B') (hΛ : Λ ≤ Λ')
    {S : Finset (Fin N)} (h : out_LongOn I E χ b z B Λ S) : out_LongOn I E χ b z B' Λ' S := by
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hD : 0 ≤ scD N := by unfold scD; positivity
  have hp3 : 0 ≤ likelihoodScale N ^ (1/3:ℝ) := Real.rpow_nonneg hp _
  have ha : 0 ≤ a0 I.d N := add_nonneg (mul_nonneg hD hp3) (div_nonneg hq (sq_nonneg _))
  exact ⟨out_long_small_mono E I b z S S _ _ subset_rfl hΛ hh.le h.small,
    contact_prices_restrict I E hE ht hN hh b z _ _ subset_rfl _ _ hΛ h.prices,
    fun i => (h.cap i).trans hΛ, inl_ext_mono hΛ hh.le h.ext,
    fun i hi t hu => (h.sharp i hi t hu).trans (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hh.le ha)),
    fun u hu i => (h.centred u hu i).trans (mul_le_mul_of_nonneg_right hB (mul_nonneg hD hp3)),
    fun he i hi his t hu => (h.far he i hi his t hu).trans
      (mul_le_mul_of_nonneg_right hΛ (mul_nonneg hh.le hD)),
    h.gap, fun he i hi => (h.capr he i hi).trans hΛ⟩

theorem out_long_base {N : ℕ} (hN : 2 ≤ N) (h : ℝ) (he : h = sch1 N ∨ h = scHm N) :
    likelihoodScale N ≤ likelihoodScale N * (h / scH N) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hH : 0 < scH N := by unfold scH powScale; positivity
  refine le_mul_of_one_le_right (by unfold likelihoodScale; positivity) ((one_le_div hH).mpr ?_)
  rcases he with rfl | rfl
  · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  · exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

theorem out_long_pp {N : ℕ} {h : ℝ} (hh : 0 < h) : 0 ≤ pPlus h N := by
  unfold pPlus muPlus likelihoodScale hc scD scW powScale
  positivity

/-- The information needed after the two component removals. -/
structure out_LongCut {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (Z : ℝ → Config N)
    (δ B Λ : ℝ) (m₁ : ℕ) (S₁ S₀ : Finset (Fin N)) : Prop where
  src : I.IsContactList E Z δ Λ m₁ S₁
  sub : S₀ ⊆ S₁
  tgt : I.IsContactList E Z δ Λ m₁ S₀
  test : ∀ S ⊆ S₁, ∀ b, out_LongOn I E χ b (Z (I.from' b)) B Λ S
  iso : ∀ b, ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Small E I b (Z (I.from' b) i) (Z (I.from' b) j) →
      Isolated E I Z S₁ i
  row : ∀ b, ∀ i ∈ S₀, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) b S₁ i ≤
      I.h * (charge N / I.d ^ 2 + I.h)

end ChaosF.Proofs
