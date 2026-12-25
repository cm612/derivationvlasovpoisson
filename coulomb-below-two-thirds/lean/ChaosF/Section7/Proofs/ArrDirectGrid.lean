module

public import ChaosF.Section7.Proofs.ArrRepeatShift
public import ChaosF.Section7.Proofs.ArrRepeatSetup

/-! # Discretization of the direct edge, speed and matrix weight -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

abbrev arr_Scales := (ℝ × ℝ) × ℝ × ℝ

structure arr_DGrid (N : ℕ) (E : Env) (K : Finset arr_Scales) : Prop where
  valid : ∀ p ∈ K, p.1.1 ∈ Icc (E.ε N) (scRho N) ∧ p.1.2 ∈ Icc (scBf N/4) (4*logScale N^2) ∧
    scRdir N ≤ p.2.1 ∧ 0 < p.2.2
  cover : ∀ z ∈ Icc (E.ε N) (scRho N), ∀ u ∈ Icc (scBf N/2) (4*logScale N^2),
    ∀ y ∈ Icc (scRdir N) ((N:ℝ)^6), ∀ v ∈ Icc (scTau N^2) 1, ∃ p ∈ K,
      p.1.1 ∈ Icc z (2*z) ∧ u ∈ Icc p.1.2 (2*p.1.2) ∧
        p.2.1 ∈ Icc y (2*y) ∧ v ∈ Icc p.2.2 (2*p.2.2)

theorem arr_direct_grid :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : Env, BetaRange E.β →
      ∃ K, arr_DGrid N E K ∧ (K.card:ℝ) ≤ C*(Real.log N)^4 ∧ (K.card:ℝ) ≤ (N:ℝ)^22 := by
  obtain ⟨C,hC,n,hgrid⟩ := arr_visit_grid
  refine ⟨16384*C,by positivity,n+3,?_⟩
  intro N hn E hβ
  obtain ⟨P,hP,hP',hp,hp'⟩ := hgrid N (by omega) (by omega) E hβ
  obtain ⟨R,hR,hR',hr,hr'⟩ := arr_positive_grid (N:=N) (by omega)
  let G := (R.image fun x => 2*x).filter fun x => scRdir N ≤ x
  have hG : (G.card:ℝ) ≤ R.card := Nat.cast_le.mpr
    ((Finset.card_filter_le _ _).trans Finset.card_image_le)
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hl : logScale N ≤ 2 * Real.log N := by
    change Real.log (2*N) ≤ _
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by exact_mod_cast (show 2 ≤ N by omega) : (2:ℝ)≤N)]
  refine ⟨P ×ˢ (G ×ˢ R),⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨p,y,v⟩ he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp he
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp h₂
    exact ⟨(hp p h₁).1,(hp p h₁).2,(Finset.mem_filter.mp h₃).2,hr _ h₄⟩
  · intro z hz u hu y hy v hv
    have h₀ : ((N:ℝ)^10)⁻¹ ≤ scRdir N := by
      unfold scRdir scRf powScale
      rw [← Real.rpow_natCast,← Real.rpow_neg hn₀.le,← Real.rpow_add hn₀]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    have h₁ : ((N:ℝ)^10)⁻¹ ≤ scTau N^2 := by
      unfold scTau powScale
      rw [← Real.rpow_natCast,← Real.rpow_neg hn₀.le,← Real.rpow_mul_natCast hn₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
    obtain ⟨p,hp,z₁,z₂,u₁,u₂⟩ := hp' z hz u hu
    obtain ⟨r,hr,r₁,r₂⟩ := hr' y ⟨h₀.trans hy.1,hy.2⟩
    obtain ⟨t,ht,t₁,t₂⟩ := hr' v ⟨h₁.trans hv.1,hv.2.trans (one_le_pow₀ hn₁)⟩
    have hg : 2*r ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hr,hy.1.trans r₂⟩
    exact ⟨(p,2*r,t),Finset.mem_product.mpr ⟨hp,Finset.mem_product.mpr ⟨hg,ht⟩⟩,
      ⟨z₁,z₂⟩,⟨u₁,u₂⟩,⟨r₂,mul_le_mul_of_nonneg_left r₁ zero_le_two⟩,⟨t₁,t₂⟩⟩
  · simp only [Finset.card_product,Nat.cast_mul]
    have hll := st_logScale_one (show 2≤N by omega)
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hn₁
    calc
      _ ≤ C*(2*Real.log N)^2 * (64*Real.log N*(64*Real.log N)) := by
        have hpp : (P.card:ℝ) ≤ C*(2*Real.log N)^2 := hP.trans (by gcongr)
        have hgg := hG.trans hR
        gcongr
      _ = _ := by ring
  · simp only [Finset.card_product,Nat.cast_mul]
    calc
      _ ≤ (N:ℝ)^10*((N:ℝ)^6*(N:ℝ)^6) := by
        have hgg := hG.trans hR'
        gcongr
      _ = _ := by ring

end ChaosF.Proofs
