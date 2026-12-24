module
public import ThermalChaos.Infra.Flow.Regularized

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

/-- Continuity of each pair distance on the lifted configuration space. -/
theorem fd_distance_continuous {N : ℕ} (g : Geometry)
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2)) (i j : Fin N) :
    Continuous (fun z : LiftConfig N=>distance g (z i).1 (z j).1) := by
  let Q : LiftConfig N→Pos×Pos := fun z=>((z i).1,(z j).1)
  have hQ : Continuous Q := (continuous_fst.comp (continuous_apply i)).prodMk (continuous_fst.comp (continuous_apply j))
  change Continuous ((fun p : Pos×Pos=>distance g p.1 p.2) ∘ Q)
  exact hc.comp hQ

/-- Uniform positive margin of a strictly separated continuous path,
adapted from Part C Measurability.exists_margin. -/
theorem fd_exists_margin (g : Geometry) {N : ℕ} (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    {γ : ℝ→LiftConfig N} {T ρ : ℝ} (hT : 0≤T) (hγ : ContinuousOn γ (Icc 0 T))
    (hsep : SepOn g ρ T γ) :
    ∃ ε : ℝ,0<ε ∧ ∀ t∈Icc 0 T,∀ i j : Fin N,i≠j→ρ+ε≤distance g (γ t i).1 (γ t j).1 := by
  have hpair : ∀ i j : Fin N,∃ ε : ℝ,0<ε ∧ ∀ t∈Icc 0 T,i≠j→ρ+ε≤distance g (γ t i).1 (γ t j).1 := by
    intro i j
    by_cases hij : i=j
    · exact ⟨1,one_pos,fun t _ h=>absurd hij h⟩
    · have h := (fd_distance_continuous g hc i j).comp_continuousOn hγ
      obtain ⟨t₀,ht₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) h
      refine ⟨distance g (γ t₀ i).1 (γ t₀ j).1-ρ,sub_pos.mpr (hsep t₀ ht₀ i j hij),?_⟩
      intro t ht _
      have hh := isMinOn_iff.mp hmin t ht
      simp only [Function.comp_apply] at hh
      linarith
  choose ε hepos he using hpair
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ),∀ i j,x≤ε i j :=
    Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hepos i j)) fun x hx=>hx.2.le
  obtain ⟨x,hx,hxpos⟩ := (hev.and (eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioi (0:ℝ))).exists
  exact ⟨x,hxpos,fun t ht i j hij=>(add_le_add le_rfl (hx i j)).trans (he i j t ht hij)⟩

/-- Strict separation extends beyond the right endpoint. -/
theorem fd_exists_extension (g : Geometry) {N : ℕ} (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    {γ : ℝ→LiftConfig N} {T ρ : ℝ} (hT : 0≤T) (hγ : Continuous γ)
    (hsep : SepOn g ρ T γ) :
    ∃ S : ℝ,T<S ∧ SepOn g ρ S γ := by
  have hev : ∀ᶠ t in 𝓝 T,∀ i j : Fin N,i≠j→ρ<distance g (γ t i).1 (γ t j).1 :=
    Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>by
      by_cases hij : i=j
      · exact Filter.Eventually.of_forall fun _ h=>absurd hij h
      · have h := (fd_distance_continuous g hc i j).comp hγ
        exact ((h.tendsto T).eventually (lt_mem_nhds (hsep T ⟨hT,le_rfl⟩ i j hij))).mono fun t ht _=>ht
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨T+ε/2,by linarith,?_⟩
  intro t ht i j hij
  by_cases htT : t≤T
  · exact hsep t ⟨ht.1,htT⟩ i j hij
  · have hh : dist t T<ε := by rw [Real.dist_eq,abs_lt];constructor <;> linarith [ht.2,lt_of_not_ge htT]
    exact hball hh i j hij

/-- FD3, using the distance continuity and zero-test clauses from GA4. -/
theorem fd_agree_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (L : NNReal)
    (a : (Fin N → Pos) → (Fin N → Pos)) (ha : LipschitzWith L a)
    (hag : ∀ Z : LiftConfig N, (∀ i j : Fin N, i ≠ j → ρ ≤ distance g (Z i).1 (Z j).1) →
        ∀ i, a (fun k => (Z k).1) i = particleAcceleration g s Z i)
    (Φ : ℝ → LiftConfig N → LiftConfig N) (hΦ0 : ∀ Z, Φ 0 Z = Z)
    (hΦd : ∀ Z t, HasDerivAt (fun r => Φ r Z) (fun i => ((Φ t Z i).2, a (fun k => (Φ t Z k).1) i)) t)
    (Z : LiftConfig N) (T : ℝ) (hT : 0 ≤ T) (hsep : SepOn g ρ T (fun t => Φ t Z))
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y,distance g x y=0↔x-y∈singularSet g) :
    ∃ S : ℝ, T < S ∧ ∃ γ, TrajectoryOn g s Z S γ ∧ ∀ t ∈ Icc 0 T, γ t = Φ t Z := by
  have hΦc : Continuous (fun t=>Φ t Z) := continuous_iff_continuousAt.mpr fun t=>(hΦd Z t).continuousAt
  obtain ⟨S,hTS,hS⟩ := fd_exists_extension g hc hT hΦc hsep
  refine ⟨S,hTS,fun t=>Φ t Z,⟨hT.trans_lt hTS,hΦ0 Z,hΦc.continuousOn,?_⟩,fun _ _=>rfl⟩
  intro t ht
  refine ⟨?_,?_⟩
  · intro i j hij hcol
    have he := (hz (Φ t Z i).1 (Φ t Z j).1).mpr hcol
    linarith [hS t ht i j hij]
  · have h := (hΦd Z t).hasDerivWithinAt (s:=Icc 0 S)
    have he : (fun i=>((Φ t Z i).2,a (fun k=>(Φ t Z k).1) i))=particleField g s (Φ t Z) := by
      funext i
      exact Prod.ext rfl (hag _ (fun i j hij=>(hS t ht i j hij).le) i)
    rwa [he] at h

/-- FD4 with exactly the same distance input. -/
theorem fd_exhaust_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S T : ℝ)
    (γ : ℝ → LiftConfig N) (hγ : TrajectoryOn g s Z S γ) (hT : 0 ≤ T) (hTS : T < S)
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y,distance g x y=0↔x-y∈singularSet g) :
    ∃ ρ : ℝ, 0 < ρ ∧ SepOn g ρ T γ := by
  have hsub : Icc 0 T⊆Icc 0 S := Icc_subset_Icc le_rfl hTS.le
  have hsep : SepOn g 0 T γ := by
    intro t ht i j hij
    have hne : distance g (γ t i).1 (γ t j).1≠0 := fun h0=>(hγ.2.2.2 t (hsub ht)).1 i j hij ((hz _ _).mp h0)
    have h0 : 0≤distance g (γ t i).1 (γ t j).1 := by cases g <;> exact norm_nonneg _
    exact lt_of_le_of_ne h0 hne.symm
  obtain ⟨ε,hε,hm⟩ := fd_exists_margin g hc hT (hγ.2.2.1.mono hsub) hsep
  exact ⟨ε/2,half_pos hε,fun t ht i j hij=>(by linarith : ε/2<0+ε).trans_le (hm t ht i j hij)⟩

/-- A separated genuine trajectory agrees with the regularized flow on
its entire window. We compare them under the globally Lipschitz field,
not the singular particle field. -/
theorem fd_regular_agreement (g : Geometry) (s : Sign) {N : ℕ} (ρ : ℝ) (L : NNReal)
    (a : (Fin N→Pos)→(Fin N→Pos)) (ha : LipschitzWith L a)
    (hag : ∀ Z : LiftConfig N, (∀ i j : Fin N, i≠j→ρ≤distance g (Z i).1 (Z j).1) →
      ∀ i,a (fun k=>(Z k).1) i=particleAcceleration g s Z i)
    (Φ : ℝ→LiftConfig N→LiftConfig N) (hΦ0 : ∀ Z,Φ 0 Z=Z)
    (hΦd : ∀ Z t,HasDerivAt (fun r=>Φ r Z) (fdField a (Φ t Z)) t)
    (Z : LiftConfig N) (S T : ℝ) (γ : ℝ→LiftConfig N) (hγ : TrajectoryOn g s Z S γ)
    (hT : 0≤T) (hTS : T≤S) (hsep : SepOn g ρ T γ) :
    ∀ t∈Icc 0 T,γ t=Φ t Z := by
  have hsub : Icc 0 T⊆Icc 0 S := Icc_subset_Icc le_rfl hTS
  have hf (t : ℝ) (ht : t∈Ico 0 T) : HasDerivWithinAt γ (fdField a (γ t)) (Ici t) t := by
    have hd := (hγ.2.2.2 t (hsub ⟨ht.1,ht.2.le⟩)).2
    have he : fdField a (γ t)=particleField g s (γ t) := by
      funext i
      exact Prod.ext rfl (hag _ (fun i j hij=>(hsep t ⟨ht.1,ht.2.le⟩ i j hij).le) i)
    rw [he]
    exact (hd.mono hsub).mono_of_mem_nhdsWithin (mem_of_superset (Ico_mem_nhdsGE ht.2) fun u hu=>⟨ht.1.trans hu.1,hu.2.le⟩)
  have hc : Continuous (fun t=>Φ t Z) := continuous_iff_continuousAt.mpr fun t=>(hΦd Z t).continuousAt
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _=>fdField a)
    (s:=fun _=>univ) (K:=max 1 L) (a:=0) (b:=T)
    (fun _ _=>(fdField_lipschitz L a ha).lipschitzOnWith) (hγ.2.2.1.mono hsub) hf
    (fun _ _=>mem_univ _) hc.continuousOn (fun t _=>(hΦd Z t).hasDerivWithinAt)
    (fun _ _=>mem_univ _) (hγ.2.1.trans (hΦ0 Z).symm)

end ThermalChaos.FlowProofs
