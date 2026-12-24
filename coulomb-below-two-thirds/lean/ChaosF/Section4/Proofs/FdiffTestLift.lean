module
public import ChaosF.Section4.Proofs.TestedAnd
public import RepulsiveChaos.Restart.Pure.Canon

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Lift a polynomial family of product tests, possibly sharing a
launch time, into one Tested event. Tests at a time are intersected. -/
theorem fdiff_test_lift {N : ℕ} (E : Env) (a : ℝ) {ι : Type*} [DecidableEq ι]
    (K : Finset ι) (t : ι → ℝ) (G : ι → Set (Config N)) (m : ℕ)
    (hcard : (K.card:ℝ)≤(N:ℝ)^m)
    (hexp : (N:ℝ)^m≤Real.exp (likelihoodScale N))
    (hT : ∀ k∈K,t k∈Icc 0 E.T)
    (hG : ∀ k∈K,SampleGood (a+1) 1 (productLaw E.f (t k) N) (G k)) :
    Tested E a m (fun Z te=>∀ k∈K,t k≤te → Z (t k)∈G k) := by
  classical
  let T := K.image t
  let H := fun s => ⋂ k∈K,if t k=s then G k else univ
  have hTm : (T.card:ℝ)≤(N:ℝ)^m := (show (T.card:ℝ)≤(K.card:ℝ) by exact_mod_cast (card_image_le (s:=K) (f:=t))).trans hcard
  refine ⟨T,H,hTm,?_,?_⟩
  · intro s hs
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    let μ := productLaw E.f (t k) N
    have htest (l : ι) (hl : l∈K) :
        SampleGood (a+1) 1 μ (if t l=t k then G l else univ) := by
      by_cases he : t l=t k
      · rw [if_pos he]
        change SampleGood (a+1) 1 (productLaw E.f (t k) N) (G l)
        rw [←he]
        exact hG l hl
      · rw [if_neg he]
        exact ⟨MeasurableSet.univ,by simp⟩
    refine ⟨hT k hk,⟨K.measurableSet_biInter fun l hl=>(htest l hl).1,?_⟩⟩
    change μ (H (t k))ᶜ≤_
    unfold H
    rw [compl_iInter]
    have hcompl : (⋃ l, (⋂ (_ : l∈K),if t l=t k then G l else univ)ᶜ)=
      ⋃ l∈K,(if t l=t k then G l else univ)ᶜ := by ext Z; simp
    rw [hcompl]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _l∈K,ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := sum_le_sum fun l hl=>by simpa using (htest l hl).2
      _ = ENNReal.ofReal ((K.card:ℝ)*Real.exp (-(a+1)*likelihoodScale N)) := by rw [sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [one_mul]
        calc
          _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+1)*likelihoodScale N) :=
            mul_le_mul_of_nonneg_right (hcard.trans hexp) (Real.exp_pos _).le
          _ = _ := by rw [←Real.exp_add]; congr 1; ring)
  · intro te _ Z _ hpass k hk hkt
    have hz := hpass (t k) (mem_image.mpr ⟨k,hk,rfl⟩) hkt
    have hh := Set.mem_iInter.mp (Set.mem_iInter.mp hz k) hk
    simpa using hh

theorem fdiff_poly_times_exp (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → (N:ℝ)^m≤Real.exp (likelihoodScale N) := by
  obtain ⟨n,hn⟩ := RepulsiveChaos.polylog_le_rpow 0.05 (m:ℝ) (by norm_num) 1 (by positivity)
  refine ⟨n,?_⟩
  intro N hN hN2
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : Real.log (N:ℝ)≤logScale N := by unfold logScale RepulsiveChaos.logScale; rw [Real.log_mul (by norm_num) hn0.ne']; linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have he : (N:ℝ)^(0.05:ℝ)≤likelihoodScale N := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [likelihoodScale,eta])
  have hb : (m:ℝ)*logScale N≤(N:ℝ)^(0.05:ℝ) := by simpa [logScale] using hn N hN
  rw [←Real.exp_log hn0,←Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hL (by positivity)).trans (hb.trans he))
end ChaosF.Proofs
