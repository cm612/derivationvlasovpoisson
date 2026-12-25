module
public import ChaosF.Section5.Proofs.BallVisitCatalogue
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

noncomputable def ballVisitConfidence (N K : ℕ) (a : ℝ) : ℕ :=
  ⌈a*likelihoodScale N+100*((K:ℝ)+1)*logScale N⌉₊

/-- Exponential cardinal budget for the whole family, paid before
the disjoint tuple tests, not after selecting a random family. -/
theorem ball_visit_catalogue_exp (N K : ℕ) (hN : 2≤N) :
    ((ballVisitCatalogue N K).card:ℝ)≤Real.exp (100*((K:ℝ)+1)*logScale N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hL : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log N≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hn (by linarith)
  have he : (N:ℝ)^(48*K)=Real.exp ((48*(K:ℝ))*Real.log N) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos hn]
    push_cast
    ring_nf
  calc
    _ ≤ ((K:ℝ)+1)*(N:ℝ)^(48*K) := by exact_mod_cast ball_visit_catalogue_card N K hN
    _ ≤ Real.exp ((K:ℝ)+1)*Real.exp ((48*(K:ℝ))*Real.log N) := by
      rw [he]
      gcongr
      linarith [Real.add_one_le_exp ((K:ℝ)+1)]
    _ = Real.exp (((K:ℝ)+1)+(48*(K:ℝ))*Real.log N) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_left hlog (show 0≤48*(K:ℝ) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hL (show 0≤(K:ℝ)+1 by positivity)
      nlinarith only [h₁,h₂]

theorem ball_visit_confidence_pos (N K : ℕ) (hN : 2≤N) {a : ℝ} (ha : 0<a) :
    1≤ballVisitConfidence N K a := by
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hL : 0<logScale N := by unfold logScale RepulsiveChaos.logScale; apply Real.log_pos; exact_mod_cast (show 1<2*N by omega)
  have h := Nat.le_ceil (a*likelihoodScale N+100*((K:ℝ)+1)*logScale N)
  change a*likelihoodScale N+100*((K:ℝ)+1)*logScale N≤(ballVisitConfidence N K a:ℝ) at h
  have hh : 0<(ballVisitConfidence N K a:ℝ) := (show 0<a*likelihoodScale N+100*((K:ℝ)+1)*logScale N by positivity).trans_le h
  exact_mod_cast (show (0:ℝ)<(ballVisitConfidence N K a:ℝ) from hh)

/-- Simultaneous adaptive-mask tuple tests on all prescribed ball
families. The test variable depends on the family, but the probability
cost is absorbed in an explicit common confidence parameter. -/
theorem ball_visit_family_test {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N d K : ℕ} (hN : 2≤N) (hd : 1≤d)
    {a : ℝ} (ha : 0<a) {ι : Type} [Fintype ι]
    (support : ι→Finset (Fin N)) (hcard : ∀ i,(support i).card≤d)
    (V : Finset Pos→ι→(Fin N→α)→ℝ)
    (hm : ∀ Cs i,Measurable (V Cs i)) (h0 : ∀ Cs i Z,0≤V Cs i Z)
    (hint : ∀ Cs i,Integrable (V Cs i) (Measure.pi (fun _ : Fin N=>μ)))
    (hdep : ∀ Cs i Z Z', (∀ j∈support i,Z j=Z' j)→V Cs i Z=V Cs i Z') :
    let P := Measure.pi (fun _ : Fin N=>μ)
    let n := ballVisitConfidence N K a
    ∃ G : Set (Fin N→α), MeasurableSet G ∧
      P Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z∈G,∀ Cs∈ballVisitCatalogue N K, ∀ w : ι→ℝ,(∀ i,0≤w i ∧ w i≤1)→
      ∀ J : ℝ,0≤J→(∀ j,∑ i∈Finset.univ.filter (fun i=>j∈support i),w i*V Cs i Z≤J) →
        ∑ i,w i*V Cs i Z≤2*Real.exp 1*(∑ i,∫ X,V Cs i X ∂P)+2*(n:ℝ)*(d:ℝ)*J := by
  intro P n
  have hn := ball_visit_confidence_pos N K hN ha
  choose H hHm hHp hH using fun Cs=>RepulsiveChaos.disjoint_tuple_test μ hd hn support hcard (V Cs)
    (hm Cs) (h0 Cs) (hint Cs) (hdep Cs)
  let Cat := ballVisitCatalogue N K
  let G := ⋂ Cs∈Cat,H Cs
  have hG : MeasurableSet G := MeasurableSet.biInter (Finset.countable_toSet _) (fun Cs _=>hHm Cs)
  refine ⟨G,hG,?_,?_⟩
  · have hn' := Nat.le_ceil (a*likelihoodScale N+100*((K:ℝ)+1)*logScale N)
    change _≤(n:ℝ) at hn'
    have hE := ball_visit_catalogue_exp N K hN
    have he : Gᶜ=⋃ Cs∈Cat,(H Cs)ᶜ := by simp [G]
    rw [he]
    calc
      _ ≤ ∑ Cs∈Cat,P (H Cs)ᶜ := measure_biUnion_finset_le Cat _
      _ ≤ ∑ _Cs∈Cat,ENNReal.ofReal (Real.exp (-(n:ℝ))) := Finset.sum_le_sum fun Cs _=>hHp Cs
      _ = ENNReal.ofReal ((Cat.card:ℝ)*Real.exp (-(n:ℝ))) := by
        rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (100*((K:ℝ)+1)*logScale N)*Real.exp (-(n:ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)
      _ ≤ _ := by rw [←Real.exp_add]; exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  · intro Z hZ Cs hCs w hw J hJ hrow
    have hz := mem_iInter.mp (mem_iInter.mp hZ Cs) hCs
    exact hH Cs Z hz w hw J hJ hrow

/-- The common confidence has only a fixed logarithmic overhead. -/
theorem ball_visit_confidence_bound (N : ℕ) (hN : 2≤N) {a C' : ℝ}
    (ha : 0<a) (hC' : 0≤C') (m' : ℕ) :
    let K := ⌈C'*logScale N^m'*likelihoodScale N⌉₊
    (ballVisitConfidence N K a:ℝ)≤(a+100*(C'+2)+1)*logScale N^(m'+1)*likelihoodScale N := by
  intro K
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn (by norm_num [eta])
  have hL : 1≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h : (2:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  have hLpow : 1≤logScale N^m' := one_le_pow₀ hL
  have hpL : 1≤logScale N^m'*likelihoodScale N := one_le_mul_of_one_le_of_one_le hLpow hp
  have hK := Nat.ceil_lt_add_one (show 0≤C'*logScale N^m'*likelihoodScale N by positivity)
  have hK' : (K:ℝ)+1≤(C'+2)*(logScale N^m'*likelihoodScale N) := by
    change (K:ℝ)<C'*logScale N^m'*likelihoodScale N+1 at hK
    nlinarith only [hK,hpL]
  have hceil := Nat.ceil_lt_add_one (show 0≤a*likelihoodScale N+100*((K:ℝ)+1)*logScale N by positivity)
  change (ballVisitConfidence N K a:ℝ)<_ at hceil
  rw [pow_succ]
  have hBig : 1≤(logScale N^m'*logScale N)*likelihoodScale N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hLpow hL) hp
  have hA : a*likelihoodScale N≤a*((logScale N^m'*logScale N)*likelihoodScale N) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hp) (one_le_mul_of_one_le_of_one_le hLpow hL)) ha.le
  nlinarith only [hceil,hBig,hA,mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hK' (zero_le_one.trans hL)) (show (0:ℝ)≤100 by norm_num)]

end ChaosF.Proofs
