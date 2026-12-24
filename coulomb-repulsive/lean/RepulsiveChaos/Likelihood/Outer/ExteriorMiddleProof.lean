module
public import RepulsiveChaos.Likelihood.Outer.ExteriorMiddlePath

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- Transfer A03/A06/A07 to a single set of stopped paths and integrate A05. -/
theorem outer_middle_integral (δ σ T pad Cdata cdata B : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ γ ≤ 1 ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      ∀ Z ∈ G, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
        IntegrableOn (fun u => scoreSum f (middleForce χ δ σ N) u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
        |∫ u in Icc 0 t, scoreSum f (middleForce χ δ σ N) u (particleFlow δ σ u Z)| ≤
          C*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  have hσ1 : σ < 1 := by linarith
  by_cases hT : 0 < T
  swap
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,le_rfl,0,fun f hf => False.elim (hT hf.T_pos)⟩
  by_cases hCd : 0 < Cdata
  swap
  · exact ⟨1,1,1,one_pos,one_pos,one_pos,le_rfl,0,fun f hf => False.elim (hCd hf.C_pos)⟩
  let a := B+4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨γ,hγ,hγ1,n₁,h_test⟩ := outer_middle_fixed_test δ σ T pad Cdata cdata a χ hχ hδ hδ' hσ hσ' ha
  obtain ⟨C₀,c₀,hC₀,hc₀,n₂,h_transfer⟩ := transferred_tests δ σ T pad Cdata cdata B a 0 hδ hδ' hσ hσ1 hB
    (by dsimp [a]; linarith)
  obtain ⟨Cg,hCg,k,n₃,h_grad⟩ := middleGrad_bounds_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨n₄,h_chain⟩ := middle_primitive_chain_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  obtain ⟨n₅,h_log⟩ := outer_log_absorb_constant Cg 2 hCg (by norm_num) k
  obtain ⟨n₆,h_exp⟩ := outer_exp_absorbs δ hδ' 6
  let C := max C₀ (2+3*T+8*(1+34*Cdata))
  refine ⟨C,c₀,γ,hC₀.trans_le (le_max_left _ _),hc₀,hγ,hγ1,
    max n₁ (max n₂ (max n₃ (max n₄ (max n₅ n₆)))),?_⟩
  intro f hf N hN hN2
  have hn1 : 1 ≤ N := by omega
  have hn0 : 0 < N := by omega
  obtain ⟨φ,hφ,hm⟩ := referenceFlow_exists hf
  have hφ' : TransportsReference T pad f φ := ⟨hφ,fun t ht s hs => (hm s hs t ht).2⟩
  let τ := avgTau δ N
  let K := middleForce χ δ σ N
  let L := Cg*logScale N^k
  have hL : 0 ≤ L := by dsimp [L]; exact mul_nonneg hCg.le (pow_nonneg (zero_le_one.trans (outer_logScale_one_le hN2)) _)
  have hLN : L ≤ N := outer_log_absorb_cap hn0 k (h_log N (by omega) hn1)
  have haw (t : ℝ) (ht : t ∈ Icc 0 T) : averagingWindow T pad τ t :=
    (h_test f hf φ hφ' N (by omega) hN2 t ht).1
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ z z', ‖middleGrad χ δ σ N f φ t z z'‖ ≤
      L*charge N*τ/(radiusR δ N)^2 := (h_grad f hf φ hφ' N (by omega) hN2 t ht).2.1
  have hK := outer_exterior_kernels hχ hn1 hδ hσ hσ1 K (by simp [K])
  have hτ := (haw 0 ⟨le_rfl,hT.le⟩).2.2
  have hreg := outer_primitive_joint (K:=K) (τ:=τ) hf hφ' hK.1 hK.2.1
    (by positivity : 0 ≤ 2*(N:ℝ)^2) hK.2.2 hτ (fun t ht => (haw t ht).2.1) N
  have hE : Measurable (fun q : ℝ × Config N => tripleForceError χ δ σ f φ (tpClamp T q.1) q.2) := outer_triple_joint (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (N:=N) hf hn1 hσ hσ1 (outer_middleGrad_joint (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (N:=N) hreg.1)
  let Bad : Set (ℝ × Config N) := {q | q.2 ∈ middleBad δ σ γ χ f φ (tpClamp T q.1)}
  have hBad : MeasurableSet Bad := outer_middleBad_measurable (N:=N) (T:=T) (δ:=δ) (σ:=σ) (χ:=χ) (γ:=γ) (f:=f) (φ:=φ) hreg.1 hreg.2 hE
  have hprob (t : ℝ) (ht : t ∈ Icc 0 T) : productLaw f t N {Z | (t,Z) ∈ Bad} ≤
      ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
    have hh := (h_test f hf φ hφ' N (by omega) hN2 t ht).2
    have heq : {Z : Config N | (t,Z) ∈ Bad} = middleBad δ σ γ χ f φ t := by
      ext Z; simp only [Bad,mem_setOf_eq,tpClamp_of_mem ht]
    rw [heq]; exact hh
  obtain ⟨G,hG,hGt⟩ := h_transfer f hf N (by omega) hN2 {0}
    (by simp [hT.le]) (by simp) Bad hBad hprob
  refine ⟨G,⟨hG.1,hG.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))⟩,?_⟩
  intro Z hZ hz
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ1 hB hf N hn1).2.1 Z
  have hz0 : particleFlow δ σ 0 Z ∉ middleBad δ σ γ χ f φ 0 := by
    have hh := (hGt Z hZ).1 0 (by simp) hstop.1
    simpa [Bad,tpClamp_of_mem (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)] using hh
  have hvol : volume {t ∈ Icc 0 (stopTime δ σ T B f Z) | particleFlow δ σ t Z ∈ middleBad δ σ γ χ f φ t} ≤
      ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
    have heq : {t ∈ Icc 0 (stopTime δ σ T B f Z) |
      particleFlow δ σ t Z ∈ middleBad δ σ γ χ f φ t} =
        {t ∈ Icc 0 (stopTime δ σ T B f Z) | (t,particleFlow δ σ t Z) ∈ Bad} := by
      ext t
      simp only [mem_setOf_eq,Bad]
      constructor <;> rintro ⟨ht,hq⟩ <;> exact ⟨ht,by simpa only [Bad,tpClamp_of_mem (show t ∈ Icc 0 T from
        ⟨ht.1,ht.2.trans hstop.2⟩)] using hq⟩
    rw [heq]; exact (hGt Z hZ).2
  have hpath := outer_middle_path_integral (δ:=δ) (σ:=σ) (B:=B) (γ:=γ) (χ:=χ) (φ:=φ) (L:=L) hf hN2 hδ hδ' hσ hσ1 hB hγ hγ1 hχ hφ'
    haw hL hLN hg (h_exp N (by omega)) Z (fun t ht => h_chain f hf φ hφ' N (by omega) hN2 Z hz t ht)
    hz0 hvol
  intro t ht
  obtain ⟨hI,hbound⟩ := hpath t ht
  have hp : 0 ≤ likelihoodScale δ N := Real.rpow_nonneg (by positivity) _
  exact ⟨hI,hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) hp) (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ N) _))⟩

end RepulsiveChaos
