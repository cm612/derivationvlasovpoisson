module
public import ThermalChaos.Infra.Flow.RegularizedPath

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

/-- General compact-parameter tube lemma, separated from the lifted
configuration topology to keep elaboration small. -/
theorem fd_tube_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {O : Set (X×Y)} (hO : IsOpen O) :
    IsOpen {y : Y | ∀ x∈K,(x,y)∈O} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hs : K ×ˢ ({y} : Set Y)⊆O := by
    rintro ⟨x,z⟩ ⟨hx,hz⟩
    have he : z=y := hz
    subst z
    exact hy x hx
  obtain ⟨u,v,hu,hv,hku,hyv,hprod⟩ := generalized_tube_lemma hK isCompact_singleton hO hs
  exact mem_of_superset (hv.mem_nhds (hyv (mem_singleton y))) (fun z hz x hx=>hprod ⟨hku hx,hz⟩)

/-- Tube lemma for strict separation of continuous regularized paths. -/
theorem fd_patch_open (g : Geometry) {N : ℕ} (ρ T : ℝ)
    (Φ : ℝ→LiftConfig N→LiftConfig N) (hΦ : Continuous (Function.uncurry Φ))
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2)) :
    IsOpen {Z : LiftConfig N | SepOn g ρ T (fun t=>Φ t Z)} := by
  let P := fun i j : Fin N=>{p : ℝ×LiftConfig N | ρ<distance g (Φ p.1 p.2 i).1 (Φ p.1 p.2 j).1}
  have hP (i j : Fin N) : IsOpen (P i j) := by
    let F : ℝ×LiftConfig N→ℝ := (fun z : LiftConfig N=>distance g (z i).1 (z j).1) ∘ Function.uncurry Φ
    have hF : Continuous F := (fd_distance_continuous g hc i j).comp hΦ
    change IsOpen (F ⁻¹' Ioi ρ)
    exact isOpen_Ioi.preimage hF
  have hp (i j : Fin N) : IsOpen {z : LiftConfig N | ∀ t∈Icc 0 T,(t,z)∈P i j} :=
    fd_tube_open isCompact_Icc (hP i j)
  have he : {Z : LiftConfig N | SepOn g ρ T (fun t=>Φ t Z)} =
      ⋂ i : Fin N,⋂ j : Fin N,⋂ (_ : i≠j),{z : LiftConfig N | ∀ t∈Icc 0 T,(t,z)∈P i j} := by
    ext z
    simp only [mem_setOf_eq,SepOn,mem_iInter,P]
    constructor
    · intro h i j hij t ht
      exact h t ht i j hij
    · intro h t ht i j hij
      exact h i j hij t ht
  rw [he]
  refine isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>?_
  by_cases hij : i=j
  · simp [hij]
  · simp only [ne_eq,hij,not_false_eq_true,iInter_true]
    exact hp i j

/-- Canonical flow equals the regularized flow on a separated patch. -/
theorem fd_patch_agreement (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ}
    (ρ : ℝ) (hρ : 0<ρ) (L : NNReal) (a : (Fin N→Pos)→(Fin N→Pos)) (ha : LipschitzWith L a)
    (hag : ∀ Z : LiftConfig N,(∀ i j : Fin N,i≠j→ρ≤distance g (Z i).1 (Z j).1) →
      ∀ i,a (fun k=>(Z k).1) i=particleAcceleration g s Z i)
    (Φ : ℝ→LiftConfig N→LiftConfig N) (hΦ0 : ∀ Z,Φ 0 Z=Z)
    (hΦd : ∀ Z t,HasDerivAt (fun r=>Φ r Z) (fdField a (Φ t Z)) t)
    (Z : LiftConfig N) (T t : ℝ) (ht : t∈Icc 0 T)
    (hsep : SepOn g ρ T (fun u=>Φ u Z))
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y,distance g x y=0↔x-y∈singularSet g) :
    liftSurvives g s t Z ∧ liftFlow g s t Z=Φ t Z := by
  obtain ⟨S,hTS,γ,hγ,he⟩ := fd_agree_of g hg s ρ hρ L a ha hag Φ hΦ0 hΦd Z T (ht.1.trans ht.2) hsep hc hz
  have hs : liftSurvives g s t Z := ⟨ht.1,S,ht.2.trans_lt hTS,γ,hγ⟩
  exact ⟨hs,(fb_liftFlow_eq g hg s Z S γ hγ t ⟨ht.1,ht.2.trans hTS.le⟩ hs).trans (he t ht)⟩

/-- FD5: open patches and relative flow continuity, with the exact
regularized acceleration and distance hypotheses from the library. -/
theorem fd_lift_open_continuous_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ)
    (hreg : ∀ ρ : ℝ,0<ρ→∃ (L : NNReal) (a : (Fin N→Pos)→(Fin N→Pos)),LipschitzWith L a ∧
      ∀ Z : LiftConfig N,(∀ i j : Fin N,i≠j→ρ≤distance g (Z i).1 (Z j).1) →
        ∀ i,a (fun k=>(Z k).1) i=particleAcceleration g s Z i)
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y,distance g x y=0↔x-y∈singularSet g) :
    (∃ U : Set (ℝ × LiftConfig N), IsOpen U ∧
        {p : ℝ × LiftConfig N | liftSurvives g s p.1 p.2} = U ∩ {p | 0 ≤ p.1}) ∧
      (∀ t : ℝ, 0 ≤ t → IsOpen {Z : LiftConfig N | liftSurvives g s t Z}) ∧
      ContinuousOn (fun p : ℝ × LiftConfig N => liftFlow g s p.1 p.2) {p | liftSurvives g s p.1 p.2} := by
  let ρ := fun n : ℕ=>(1:ℝ)/(n+1)
  have hρ (n : ℕ) : 0<ρ n := by unfold ρ;positivity
  choose L a ha hag using fun n : ℕ=>hreg (ρ n) (hρ n)
  choose Φ hΦc hΦ0 hΦd hΦmp hΦinv using fun n : ℕ=>fd_reg_flow (L n) (a n) (ha n)
  let Patch := fun (n : ℕ) (T : ℝ)=>{p : ℝ×LiftConfig N | p.1<T ∧ SepOn g (ρ n) T (fun u=>Φ n u p.2)}
  have hPatch (n : ℕ) (T : ℝ) : IsOpen (Patch n T) :=
    (isOpen_lt continuous_fst continuous_const).inter ((fd_patch_open g (ρ n) T (Φ n) (hΦc n) hc).preimage continuous_snd)
  let U := ⋃ n : ℕ,⋃ T : ℝ,⋃ (_ : 0<T),Patch n T
  have hU : IsOpen U := isOpen_iUnion fun n=>isOpen_iUnion fun T=>isOpen_iUnion fun _=>hPatch n T
  let D := {p : ℝ×LiftConfig N | liftSurvives g s p.1 p.2}
  have he : D=U∩{p : ℝ×LiftConfig N | 0≤p.1} := by
    ext p
    constructor
    · rintro ⟨ht,S,hpS,γ,hγ⟩
      let T := (p.1+S)/2
      have hT : 0<T := by dsimp [T];linarith
      have hTS : T<S := by dsimp [T];linarith
      have hpT : p.1<T := by dsimp [T];linarith
      obtain ⟨r,hr,hsep⟩ := fd_exhaust_of g hg s p.2 S T γ hγ hT.le hTS hc hz
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr
      have hsepn : SepOn g (ρ n) T γ := fun t ht i j hij=>hn.trans (hsep t ht i j hij)
      have hh := fd_regular_agreement g s (ρ n) (L n) (a n) (ha n) (hag n) (Φ n) (hΦ0 n) (hΦd n) p.2 S T γ hγ hT.le hTS.le hsepn
      have hsep' : SepOn g (ρ n) T (fun t=>Φ n t p.2) := by
        intro t ht i j hij
        dsimp only
        rw [←hh t ht]
        exact hsepn t ht i j hij
      exact ⟨mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨hT,hpT,hsep'⟩⟩⟩,ht⟩
    · rintro ⟨hp,ht⟩
      obtain ⟨n,hp⟩ := mem_iUnion.mp hp
      obtain ⟨T,hp⟩ := mem_iUnion.mp hp
      obtain ⟨hT,hp⟩ := mem_iUnion.mp hp
      exact (fd_patch_agreement g hg s (ρ n) (hρ n) (L n) (a n) (ha n) (hag n)
        (Φ n) (hΦ0 n) (hΦd n) p.2 T p.1 ⟨ht,hp.1.le⟩ hp.2 hc hz).1
  refine ⟨⟨U,hU,he⟩,?_,?_⟩
  · intro t ht
    have he' : {Z : LiftConfig N | liftSurvives g s t Z}=(fun Z : LiftConfig N=>(t,Z)) ⁻¹' U := by
      ext Z
      have hh := congrArg (fun V : Set (ℝ×LiftConfig N)=>(t,Z)∈V) he
      simpa [D,ht] using iff_of_eq hh
    rw [he']
    exact hU.preimage (continuous_const.prodMk continuous_id)
  · intro p hp
    change p∈D at hp
    have hpU := (he ▸ hp).1
    obtain ⟨n,hpU⟩ := mem_iUnion.mp hpU
    obtain ⟨T,hpU⟩ := mem_iUnion.mp hpU
    obtain ⟨hT,hpU⟩ := mem_iUnion.mp hpU
    apply (hΦc n).continuousWithinAt.congr_of_eventuallyEq_of_mem _ hp
    have hev : ∀ᶠ q in 𝓝[D] p,q∈Patch n T := mem_nhdsWithin_of_mem_nhds ((hPatch n T).mem_nhds hpU)
    filter_upwards [hev, eventually_mem_nhdsWithin (s:=D) (a:=p)] with q hq hqD
    exact (fd_patch_agreement g hg s (ρ n) (hρ n) (L n) (a n) (ha n) (hag n)
        (Φ n) (hΦ0 n) (hΦd n) q.2 T q.1 ⟨(he ▸ hqD).2,hq.1.le⟩ hq.2 hc hz).2

end ThermalChaos.FlowProofs
