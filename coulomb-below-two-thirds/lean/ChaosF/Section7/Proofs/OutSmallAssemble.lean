module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallClean
public import ChaosF.Section7.Proofs.OutLongInputs
public import ChaosF.Section7.Proofs.OutLongOn

/-! # A common exceptional set for slow pairs, triples, speeds, balls and degrees -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S7 Classical
open scoped ENNReal

def out_SmallDegreeEvent (T pad Cf cf : ℝ) : Prop :=
  ∀ a : ℝ, 0<a → ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
    ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T → ∀ b,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
      ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*likelihoodScale N ∧
        out_SmallDegrees E I b (C*logScale N^m) Dᶜ Z

def out_SmallSlowEvent (T pad Cf cf : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
    ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T → ∀ b,
      ∃ U : Set (Fin 2 → Phase), MeasurableSet U ∧
        (N:ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw E.f (I.from' b)) U ≤
          ENNReal.ofReal (C * logScale N^m * likelihoodScale N) ∧
        ∀ w : Fin 2 → Phase, Small E I b (w 0) (w 1) →
          I.pu E b (w 0) (w 1) < 2*Uof E I b (w 0) (w 1) → w ∈ U

def out_SmallTripleEvent (T pad Cf cf : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
    ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T → ∀ b,
      ∃ V : Set (Fin 3 → Phase), MeasurableSet V ∧
        (N:ℝ≥0∞)^3 * (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw E.f (I.from' b)) V ≤
          ENNReal.ofReal (C * logScale N^m * likelihoodScale N) ∧
        ∀ w : Fin 3 → Phase, (∀ j, ‖(w j).2‖ ≤ logScale N^2) → Small E I b (w 0) (w 1) →
          ∀ y ∈ Icc I.d (2*scDprime N), I.pr E b (w 0) (w 2) ≤ y →
            max (y/I.h) ‖(w 0).2-(w 2).2‖ < Uof E I b (w 0) (w 1)*I.d/y → w ∈ V

private theorem out_small_card {N : ℕ} (A B C D H : Finset (Fin N)) {r : ℝ}
    (ha : (A.card:ℝ) ≤ r) (hb : (B.card:ℝ) ≤ r) (hc : (C.card:ℝ) ≤ r)
    (hd : (D.card:ℝ) ≤ r) (hh : (H.card:ℝ) ≤ r) :
    ((A ∪ B ∪ C ∪ D ∪ H).card:ℝ) ≤ 5*r := by
  have hU (X Y : Finset (Fin N)) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ)+Y.card := by
    exact_mod_cast card_union_le X Y
  linarith only [ha,hb,hc,hd,hh,hU A B,hU (A ∪ B) C,hU (A ∪ B ∪ C) D,hU (A ∪ B ∪ C ∪ D) H]

theorem out_small_assemble (T pad Cf cf a : ℝ) (ha : 0<a)
    (hdeg : out_SmallDegreeEvent T pad Cf cf) (hslow : out_SmallSlowEvent T pad Cf cf)
    (htriple : out_SmallTripleEvent T pad Cf cf) :
    ∃ C : ℝ, 0<C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N≥N₀, 2≤N → ∀ I : Step N, I.Scales → I.d=scd1 N → I.InTime T → ∀ b,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card:ℝ) ≤ C*logScale N^m*(likelihoodScale N*(I.h/scH N)) ∧
          SmallTests E I b (C*logScale N^m) Dᶜ Z := by
  obtain ⟨U,hU,mU,n₁,hpair⟩ := hslow
  obtain ⟨V,hV,mV,n₂,htr⟩ := htriple
  obtain ⟨A,hA,n₃,hcov⟩ := out_gap_cover (a+1+1+1) U (by linarith) hU mU 2 (by decide)
  obtain ⟨B,hB,n₄,hcov'⟩ := out_gap_cover (a+1+1+1) V (by linarith) hV mV 3 (by decide)
  obtain ⟨C,hC,n₅,hspd⟩ := speed_tail_proof T pad Cf cf (a+1+1) (by linarith)
  obtain ⟨D,hD,n₆,hball⟩ := out_small_ball_batch T pad Cf cf (a+1+1) (by linarith)
  obtain ⟨F,hF,m,n₇,hdegree⟩ := hdeg (a+1+1) (by linarith)
  let K := 1+A+B+C+D+F
  let k := mU+mV+m+14
  have hK : 1≤K := by unfold K; linarith
  refine ⟨100*K^2,by positivity,k*2+8,n₁+n₂+n₃+n₄+n₅+n₆+n₇,?_⟩
  intro E hE he N hn hN I hs hd ht b
  subst T
  obtain ⟨P,hP,hp,hpair'⟩ := hpair E hE rfl N (by omega) hN I hs hd ht b
  obtain ⟨Q,hQ,hq,htr'⟩ := htr E hE rfl N (by omega) hN I hs hd ht b
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have hfrom := miss_from_mem ht b
  obtain ⟨hμ,hprod⟩ := dns_markLaw_facts hE.data.toDensData _ (miss_padded hE ht hfrom)
  have : IsProbabilityMeasure μ := hμ
  obtain ⟨G₁,g₁,f₁⟩ := hcov N (by omega) hN 1 le_rfl μ P hP (by simpa only [mul_one] using hp)
  obtain ⟨G₂,g₂,f₂⟩ := hcov' N (by omega) hN 1 le_rfl μ Q hQ (by simpa only [mul_one] using hq)
  have hp₀ : I.from' b ∈ Icc 0 E.T := ⟨ht.start.trans hfrom.1,hfrom.2.trans ht.stop⟩
  obtain ⟨G₃,g₃,f₃⟩ := hspd E.f hE.data N (by omega) hN _ hp₀
  obtain ⟨G₄,g₄,f₄⟩ := hball E hE rfl N (by omega) hN I hs hd ht b
  obtain ⟨G₅,g₅,f₅⟩ := hdegree E hE rfl N (by omega) hN I hs hd ht b
  let ν := productLaw E.f (I.from' b) N
  have g₁' : SampleGood (a+1+1+1) 1 ν G₁ := by unfold ν; rw [hprod N]; exact g₁
  have g₂' : SampleGood (a+1+1+1) 1 ν G₂ := by unfold ν; rw [hprod N]; exact g₂
  have g₁₂ := out_grid_inter hN (a+1+1) ν _ _ g₁' g₂'
  have g₁₂₃ := out_grid_inter hN (a+1) ν _ _ g₁₂ g₃
  have g₄₅ := out_grid_inter hN (a+1) ν _ _ g₄ g₅
  refine ⟨_,out_grid_inter hN a ν _ _ g₁₂₃ g₄₅,?_⟩
  rintro Z ⟨⟨⟨hz₁,hz₂⟩,hz₃⟩,hz₄,hz₅⟩
  obtain ⟨D₁,hd₁,hh₁⟩ := f₁ Z hz₁
  obtain ⟨D₂,hd₂,hh₂⟩ := f₂ Z hz₂
  let D₃ := univ.filter (fun i => logScale N^2 < ‖(Z i).2‖)
  have hd₃ : (D₃.card:ℝ) ≤ C*likelihoodScale N := by
    refine le_trans ?_ (f₃ Z hz₃)
    calc
      _ = ∑ _i ∈ D₃, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨D₄,hd₄,hh₄⟩ := f₄ Z hz₄
  obtain ⟨D₅,hd₅,hh₅⟩ := f₅ Z hz₅
  let L := logScale N
  let Λ := K*L^k
  have hl : 1≤L := st_logScale_one hN
  have hΛ : 1≤Λ := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hl)
  have hΛ' : 0≤Λ := zero_le_one.trans hΛ
  have hmono {B : ℝ} {l : ℕ} (h : B ≤ K) (hl' : l ≤ k) : B*L^l ≤ Λ :=
    mul_le_mul h (pow_le_pow_right₀ hl hl') (by positivity) (zero_le_one.trans hK)
  have hf : F*L^m ≤ Λ := hmono (by unfold K; linarith) (by unfold k; omega)
  have hg : D*L^14 ≤ Λ := hmono (by unfold K; linarith) (by unfold k; omega)
  let H := D₁ ∪ D₂ ∪ D₃ ∪ D₄ ∪ D₅
  have hpp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hscale : 100*K^2*logScale N^(k*2+8) = 100*Λ^2*logScale N^8 := by
    unfold Λ L
    rw [pow_add,pow_mul,mul_pow]; ring
  rw [hscale]
  refine ⟨H,?_,?_⟩
  · have hA' : A*L^(mU+1) ≤ Λ := hmono (by unfold K; linarith) (by unfold k; omega)
    have hB' : B*L^(mV+1) ≤ Λ := hmono (by unfold K; linarith) (by unfold k; omega)
    have hC' : C ≤ Λ := (show C≤K by unfold K; linarith).trans
      (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hl))
    simp only [mul_one] at hd₁ hd₂
    have hcount := out_small_card D₁ D₂ D₃ D₄ D₅
      (hd₁.trans (mul_le_mul_of_nonneg_right hA' hpp))
      (hd₂.trans (mul_le_mul_of_nonneg_right hB' hpp))
      (hd₃.trans (mul_le_mul_of_nonneg_right hC' hpp))
      (hd₄.trans (mul_le_mul_of_nonneg_right hg hpp))
      (hd₅.trans (mul_le_mul_of_nonneg_right hf hpp))
    have hscale' : likelihoodScale N ≤ likelihoodScale N*(I.h/scH N) := by
      rcases hs with h|h|h
      · rw [h.1,div_self (by unfold scH powScale; positivity : scH N ≠ 0),mul_one]
      · exact out_long_base hN I.h (Or.inl h.1)
      · exact out_long_base hN I.h (Or.inr h.1)
    refine hcount.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul ((by nlinarith : 5*Λ ≤ 100*Λ^2).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hl))) hscale' hpp (by positivity)
  · have hsub (i) (hi : i ∈ Hᶜ) :
        i ∉ D₁ ∧ i ∉ D₂ ∧ i ∉ D₃ ∧ i ∉ D₄ ∧ i ∉ D₅ := by
      simpa only [H,Finset.mem_compl,Finset.mem_union,not_or,and_assoc] using hi
    have hvel (i) (hi : i ∈ Hᶜ) : ‖(Z i).2‖ ≤ logScale N^2 :=
      le_of_not_gt fun h => (hsub i hi).2.2.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hsub₅ : Hᶜ ⊆ D₅ᶜ := fun i hi => mem_compl.mpr (hsub i hi).2.2.2.2
    have hdeg' := out_small_degrees_mono (miss_step_scales I hN hs).1.le hsub₅ hf hh₅
    refine out_small_clean hN I E b hs hd Z Hᶜ Λ hΛ hvel hdeg' ?_ P Q hpair' htr' ?_ ?_
    · intro x n M hm hw
      refine (hh₄ x n M hm ?_).trans hg
      intro e
      obtain ⟨h,hsm,hx⟩ := hw e
      exact ⟨fun j => ⟨(hsub _ (h j)).2.2.2.1,hvel _ (h j)⟩,hsm,hx⟩
    · intro M hm hw
      obtain ⟨j,hj⟩ := hh₁ M hm hw
      exact ⟨j,fun h => (hsub _ h).1 hj⟩
    · intro M hm hw
      obtain ⟨j,hj⟩ := hh₂ M hm hw
      exact ⟨j,fun h => (hsub _ h).2.1 hj⟩

end ChaosF.Proofs
