module

public import CoulombCutoff.Long.S4Pair.ShortAverageSlice
public import CoulombCutoff.Long.S4Pair.FixedCoreOrig

/-! The exponential time budget for the cutoff, acceleration and omitted-set
tests. Separate from the sparse encounter graph at block starts. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

set_option maxHeartbeats 1200000 in
/-- The concrete bad tests are measurable for the characteristic flow
and cutoff data of the manuscript. -/
theorem shortAvg_badTests_measurable_of_datum {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩)
    {Cb cc M C₁ C₂ A B U : ℝ} {tl Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ)
    (htl : ContinuousOn (fun q : ℝ × Config N => tl q.1 q.2) (Icc 0 T ×ˢ univ))
    {G : ℝ → Config N → Finset (Fin N)}
    (hG : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ G q.1 q.2}) :
    MeasurableSet (shortAvgBadTests e Cb cc T M C₁ C₂ A B U tl Φ G) := by
  have hN : 1 ≤ N := by have := hS.two_le; omega
  have hε : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  obtain ⟨-,hc,-,hF⟩ := hΦ.long_facts hε hS.kernel
  have hφc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  have hβ : e.β = β := congrArg PairEnv.β he
  have hκ : e.κ = κ := congrArg PairEnv.κ he
  have hfield : Continuous (fun q : ℝ × Pos => selfField e.ω e.f q.1 q.2) := by
    rw [show e.ω = ω from congrArg PairEnv.ω he, show e.f = f from congrArg PairEnv.f he]
    exact hS.sol.field_continuous
  have hf' : Continuous (particleField e.Kε : Config N → Config N) := by
    rw [show e.Kε = Kε from congrArg PairEnv.Kε he]
    exact hF
  have hc' : Continuous (fun p : ℝ × ℝ × Phase => e.φ p.1 p.2.1 p.2.2) := by
    rw [show e.φ = φ from congrArg PairEnv.φ he]
    exact hφc
  have hO : MeasurableSet {Z : Config N | OccupationCondition e.β C₁ C₂ Z} := by
    rw [hβ]
    exact (s3Transfer_occ_isClosed β C₁ C₂ N).measurableSet
  have hctx : e.sctx = shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ :=
    congrArg PairEnv.sctx he
  have hcut (s : ℝ) : Continuous (fun Z : Config N =>
      shiftCutoff e.sctx Cb (cutoffScale e.β N) cc (mLong e.β e.κ N) s Z) := by
    rw [hctx,hβ,hκ]
    exact (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).measAux_continuous_shiftCutoff
      hφc hP.profile.contDiff.continuous hε hN s
  exact shortAvg_badTests_measurable e hP.T_pos.le hO htl (funext hΦ.zero) hc hf' hc' hfield hcut hG

theorem shortAvg_stopped_basic_tests_capped {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cb : ℝ} (hCb : 0 < Cb) {σcap : ℝ} (hcap : 0 < σcap) :
    ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
    ∀ σ : ℝ, 0 < σ → ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧ σ' ≤ σcap ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ →
    ∃ CA : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ →
      ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ G : ℝ → Config N → Finset (Fin N),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood e N t Z σ (G t Z)) →
      ∀ B M : ℝ,
      let tests := shortAvgBadTests e Cb cc T M C₁ C₂ (CA*lScale N^σ'*M1Long β N)
        (CA*lScale N^σ'*pLong β κ N) (CA*lScale N^σ'*(mLong β κ N*M1Long β N)) tl Φ G
      MeasurableSet tests →
      let a := Real.exp ((B-A)*pLong β κ N/2)
      initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
        (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
          B*pLong β κ N) ∧ ENNReal.ofReal a <
        volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ tests}} ≤ ENNReal.ofReal (T*a) := by
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem,hP.T_pos,hP.β_mem,hP.c_pos,hP.κ_mem,hP.datum,hP.mollifier,hP.moll_const⟩
  obtain ⟨Kocc, -, HO⟩ := fixedCore_origGood
  obtain ⟨c₁₀, θ, σO, hc₁₀, hθ, hσO, HO⟩ := HO ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  obtain ⟨σT, hσT, HT⟩ := transfer_through_change ω T β c κ W n fin ϕ Cg hLD
    χ hP.profile C₀ Cb hCb
  obtain ⟨Cref, -, HΛ⟩ := hShift_dominated ω T β c κ W n fin ϕ Cg hLD χ hP.profile C₀
  obtain ⟨_, _, HN⟩ := shortAvg_shifted_basic ω T β c C₀ κ χ W n fin ϕ Cg hP
  refine ⟨c₁₀, θ, hc₁₀, hθ, fun c₁ hc₁ hc₁le cc hcc hccle σ hσ => ?_⟩
  let σ' := min σcap (min σ (min σO σT))
  have hσ' : 0 < σ' := lt_min hcap (lt_min hσ (lt_min hσO hσT))
  have hσ'cap : σ' ≤ σcap := min_le_left _ _
  have hσ's : σ' ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hσ'o : σ' ≤ σO := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ't : σ' ≤ σT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, HN⟩ := HN Cb hCb σ' hσ'
  obtain ⟨Λ, NΛ, HΛ⟩ := HΛ σ' hσ'
  let CΛ := Λ * (Cref/Cb)
  refine ⟨σ',hσ',hσ's,hσ'cap,fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨c₀,hc₀,HO⟩ := HO c₁ hc₁ hc₁le cc hcc hccle σ' hσ' hσ'o CΛ C₁ C₂ hC₁
  obtain ⟨Cσ,NO,HO⟩ := HO (A+1) (by linarith)
  obtain ⟨CA,NN,HN⟩ := HN (2*A+3) (by linarith) C₁ (Kocc*C₂) hC₁
  obtain ⟨NT,HT⟩ := HT σ' hσ' hσ't Cσ CΛ c₀ C₁ C₂ hc₀ (2*A+3) (1/2) (by norm_num)
  obtain ⟨Np,Hp⟩ := eventually_atTop.1
    ((fixedCoreNew_tendsto_pLong hP.β_mem.1 hP.κ_mem.1.le).eventually_ge_atTop (Real.log 2))
  refine ⟨CA, max (max NΛ NO) (max NN (max NT Np)), ?_⟩
  intro f φ N Kε ob hS hN e he tl htl Φ hΦ G hG B M tests htests
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNΛ,hNO⟩,hNN,hNT,hNp⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol,hS.init,hS.disp,hS.char⟩
  apply shortAvg_stopped_shifted_cover hP hS hΦ htests (Hp N hNp)
  intro t ht
  let O : Set (Config N) := {Z | OccupationCondition β C₁ C₂ Z}
  let I := ShiftImage e.sctx Kε (vlasovMeasure e.g t) β κ Cb σ' Cσ c₀ C₁ C₂ CΛ t N
  let S : Set (Config N) := {Z | OccupationCondition β C₁ (Kocc*C₂) Z ∧
    ¬ (((∀ ev : Fin N → Pos, e.ResidualEq N t Z ev →
      ∀ i, ‖ev i‖ ≤ CA*lScale N^σ'*M1Long e.β N) ∧
      (∃ G₀ : Finset (Fin N), IsRowGoodLong e N t Z σ' G₀ ∧
        (G₀ᶜ.card : ℝ) ≤ CA*lScale N^σ'*pLong e.β e.κ N)) ∧
      (∀ i, e.Bi Cb N t Z i ≤ CA*lScale N^σ'*(mLong e.β e.κ N*M1Long e.β N)))}
  obtain ⟨Gorig,hGorig,hGO⟩ := HO f φ N Kε ob hS hNO e he tl htl t ht
  have hΛt := HΛ f φ hLS N hNΛ Kε hS.kernel t ht
  have hbound : ∀ z y : Phase, |hShift e.sctx Kε e.g N (mLong β κ N) t z y| ≤
      bHat e.sctx Cb (cutoffScale β N) (CΛ*lScale N^σ') N (mLong β κ N) t z y := by
    intro z y
    subst e
    have hscalar : CΛ*lScale N^σ' = (Λ*lScale N^σ')*(Cref/Cb) := by dsimp [CΛ]; ring
    rw [hscalar, shortAvg_bHat_rescale _ hCb.ne']
    exact hΛt z y
  have hT := HT f φ hLS N hNT Kε hS.kernel t ht
    (by subst e; exact hbound) S (by subst e; exact HN f φ N Kε ob hS hNN t ht)
  have hexp : Real.exp (1/2*pLong β κ N - (2*A+3)*pLong β κ N/2) =
      Real.exp (-((A+1)*pLong β κ N)) := by congr 1 <;> ring
  rw [hexp] at hT
  refine ⟨O,Gorig,I,S,tl t,e.orig N t, by subst e; exact hGorig,?_,?_⟩
  · subst e
    rw [inter_comm]
    exact hT
  · intro Z hZ
    have hbad : (t,Z) ∈ shortAvgBadTests e Cb cc T M C₁ C₂ (CA*lScale N^σ'*M1Long β N)
      (CA*lScale N^σ'*pLong β κ N) (CA*lScale N^σ'*(mLong β κ N*M1Long β N)) tl Φ G := hZ
    have hocc : Z ∈ O := by subst e; exact hbad.1
    refine ⟨hocc,fun hg => ?_⟩
    obtain ⟨hinv,him,hocc',hnear⟩ := hGO Z hg hocc
    refine ⟨hinv,him,hocc',fun hn => ?_⟩
    obtain ⟨G₀,hG₀,hcard⟩ := hn.1.2
    have hN1 : 1 ≤ N := by have := hS.two_le; omega
    have hcnt := (shortAvg_omitted_card_of_smaller_loss e t (tl t Z) hN1 hσ's hG₀
      (hG t ht (tl t Z))).trans hcard
    have hpair : t ∈ Ioo 0 T := hbad.2.1.1
    have hclose : ∀ i, ‖tl t Z i - Z i‖ ≤ etaScale e.β N := by
      intro i
      subst e
      exact (shortAvg_shifted_mark_close _ hinv him i).2
    apply shortAvg_badTests_shifted hP hS e he hΦ htl G (hnear hpair Φ hΦ) hclose hbad
    subst e
    exact ⟨hn.1.1,hcnt,hn.2⟩

theorem shortAvg_stopped_basic_tests {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cb : ℝ} (hCb : 0 < Cb) :
    ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
    ∀ σ : ℝ, 0 < σ → ∃ σ' : ℝ, 0 < σ' ∧ σ' ≤ σ ∧
    ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ →
    ∃ CA : ℝ, ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ e : PairEnv, e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ →
      ∀ tl : ℝ → Config N → Config N, e.IsShiftMap Cb cc c₁ T N tl →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ G : ℝ → Config N → Finset (Fin N),
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood e N t Z σ (G t Z)) →
      ∀ B M : ℝ,
      let tests := shortAvgBadTests e Cb cc T M C₁ C₂ (CA*lScale N^σ'*M1Long β N)
        (CA*lScale N^σ'*pLong β κ N) (CA*lScale N^σ'*(mLong β κ N*M1Long β N)) tl Φ G
      MeasurableSet tests →
      let a := Real.exp ((B-A)*pLong β κ N/2)
      initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
        (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤
          B*pLong β κ N) ∧ ENNReal.ofReal a <
        volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ tests}} ≤ ENNReal.ofReal (T*a) := by
  obtain ⟨c₁₀, θ, hc₁₀, hθ, H⟩ :=
    shortAvg_stopped_basic_tests_capped hP hCb (σcap := 1) zero_lt_one
  refine ⟨c₁₀, θ, hc₁₀, hθ, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ
  obtain ⟨σ', hσ', hσs, _, H'⟩ := H c₁ hc₁ hc₁le cc hcc hccle σ hσ
  exact ⟨σ', hσ', hσs, H'⟩

end CoulombCutoff

