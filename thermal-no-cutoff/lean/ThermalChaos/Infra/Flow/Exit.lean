module
public import ThermalChaos.Infra.Flow.Energy

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set Filter Topology Metric
open scoped ENNReal

/-- Junction derivative, copied with provenance from the generic lemma
`VPFPChaos.glue_hasDerivWithinAt` in Part C ODE/Continuation.lean. -/
theorem fc_glue_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {D : ℝ → E} {S h : ℝ} (hS : 0 ≤ S) (hh : 0 ≤ h) (hfg : f S = g S)
    (hf : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt f (D t) (Icc (0 : ℝ) S) t)
    (hg : ∀ t ∈ Icc S (S + h), HasDerivWithinAt g (D t) (Icc S (S + h)) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (S + h)) :
    HasDerivWithinAt (fun u => if u ≤ S then f u else g u) (D t) (Icc (0 : ℝ) (S + h)) t := by
  set G : ℝ → E := fun u => if u ≤ S then f u else g u with hG
  have hGA : ∀ u ∈ Icc (0 : ℝ) S, G u = f u := fun u hu => if_pos hu.2
  have hGB : ∀ u ∈ Icc S (S + h), G u = g u := fun u hu => by
    by_cases hu' : u ≤ S
    · have hus : u = S := le_antisymm hu' hu.1
      rw [hus]
      show (if S ≤ S then f S else g S) = g S
      rw [if_pos le_rfl, hfg]
    · exact if_neg hu'
  have hA : ∀ t ∈ Icc (0 : ℝ) S, HasDerivWithinAt G (D t) (Icc (0 : ℝ) S) t := fun t ht =>
    (hf t ht).congr hGA (hGA t ht)
  have hB : ∀ t ∈ Icc S (S + h), HasDerivWithinAt G (D t) (Icc S (S + h)) t := fun t ht =>
    (hg t ht).congr hGB (hGB t ht)
  rcases lt_trichotomy t S with htS | htS | htS
  · have hnb : Icc (0 : ℝ) S ∈ 𝓝[Icc (0 : ℝ) (S + h)] t := by
      apply mem_nhdsWithin.2
      exact ⟨Iio S, isOpen_Iio, htS, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
    exact (hA t ⟨ht.1, htS.le⟩).mono_of_mem_nhdsWithin hnb
  · have hu := (hA S ⟨hS, le_rfl⟩).union (hB S ⟨le_rfl, by linarith⟩)
    rw [Icc_union_Icc_eq_Icc hS (by linarith)] at hu
    rw [htS]
    exact hu
  · have hnb : Icc S (S + h) ∈ 𝓝[Icc (0 : ℝ) (S + h)] t := by
      apply mem_nhdsWithin.2
      exact ⟨Ioi S, isOpen_Ioi, htS, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
    exact (hB t ⟨htS.le, ht.2⟩).mono_of_mem_nhdsWithin hnb

/-- Glue a new local solution to an existing positive trajectory. -/
theorem fc_glue_trajectory (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N)
    (S h : ℝ) (hh : 0<h) (γ ψ : ℝ→LiftConfig N) (hγ : TrajectoryOn g s Z S γ)
    (hψ0 : ψ S=γ S) (hψ : ∀ t∈Icc S (S+h),distinct g (ψ t) ∧
      HasDerivWithinAt ψ (particleField g s (ψ t)) (Icc S (S+h)) t) :
    TrajectoryOn g s Z (S+h) (fun t=>if t≤S then γ t else ψ t) := by
  let G := fun t=>if t≤S then γ t else ψ t
  have hGγ (t : ℝ) (ht : t∈Icc 0 S) : G t=γ t := if_pos ht.2
  have hGψ (t : ℝ) (ht : t∈Icc S (S+h)) : G t=ψ t := by
    by_cases h : t≤S
    · have htS : t=S := le_antisymm h ht.1
      subst t
      exact (if_pos le_rfl).trans hψ0.symm
    · exact if_neg h
  have hGd (t : ℝ) (ht : t∈Icc 0 (S+h)) :
      HasDerivWithinAt G (particleField g s (G t)) (Icc 0 (S+h)) t :=
    fc_glue_hasDerivWithinAt (D:=fun u=>particleField g s (G u)) hγ.1.le hh.le hψ0.symm
      (fun u hu=>by rw [hGγ u hu];exact (hγ.2.2.2 u hu).2)
      (fun u hu=>by rw [hGψ u hu];exact (hψ u hu).2) ht
  refine ⟨by linarith [hγ.1],(hGγ 0 ⟨le_rfl,hγ.1.le⟩).trans hγ.2.1,fun t ht=>(hGd t ht).continuousWithinAt,?_⟩
  intro t ht
  refine ⟨?_,hGd t ht⟩
  change distinct g (G t)
  by_cases htS : t≤S
  · rw [hGγ t ⟨ht.1,htS⟩]
    exact (hγ.2.2.2 t ⟨ht.1,htS⟩).1
  · rw [hGψ t ⟨(lt_of_not_ge htS).le,ht.2⟩]
    exact (hψ t ⟨(lt_of_not_ge htS).le,ht.2⟩).1

/-- FC5: uniform-step continuation excludes a compact survivor path
at finite lifetime; no limiting configuration or extension of the
force to the singular set is needed. -/
theorem fc_exit (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (Z : Config g N)
    (hd : distinct g (liftConfig g Z)) (hf : lifetime g s Z < ⊤) (K : Set (LiftConfig N))
    (hK : IsCompact K) (hKd : K ⊆ {Z | distinct g Z}) :
    ∃ t : ℝ, survives g s t Z ∧ liveLift g s t Z ∉ K := by
  have hpos : 0<lifetime g s Z := by
    obtain ⟨S,γ,hγ⟩ := fa_local_exist g hg s N (liftConfig g Z) hd
    exact (ENNReal.ofReal_pos.mpr hγ.1).trans_le (le_sSup ⟨S,rfl,γ,hγ⟩)
  obtain ⟨h,hh,hstep⟩ := fa_uniform_step g hg s hK hKd
  let L := (lifetime g s Z).toReal
  have hL : 0<L := ENNReal.toReal_pos hpos.ne' hf.ne
  have hLe : ENNReal.ofReal L=lifetime g s Z := ENNReal.ofReal_toReal hf.ne
  let t := max (L/2) (L-h/2)
  have ht : 0<t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have htL : t<L := max_lt (by linarith) (by linarith)
  have hLth : L<t+h := by linarith [le_max_right (L/2) (L-h/2)]
  have hs : survives g s t Z := (fb_survives_iff g s Z t ht.le).mpr (hLe ▸ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mpr htL)
  refine ⟨t,hs,?_⟩
  intro hKmem
  obtain ⟨ψ,hψ0,hψ⟩ := hstep t (liveLift g s t Z) hKmem
  have hγ := fb_trajectory_restrict g hg s N Z t ht hs
  have he := fc_glue_trajectory g s (liftConfig g Z) t h hh (fun t=>liveLift g s t Z) ψ hγ hψ0 hψ
  have hle : ENNReal.ofReal (t+h)≤lifetime g s Z := le_sSup ⟨t+h,rfl,_,he⟩
  have hlt : lifetime g s Z<ENNReal.ofReal (t+h) := by
    rw [←hLe]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL.le).mpr hLth
  exact lt_irrefl _ (hlt.trans_le hle)

set_option maxHeartbeats 300000 in
/-- FC6, with precisely the two distance properties from the separate
geometry block as proof inputs. -/
theorem fc_compact_set_of (g : Geometry) (N : ℕ) (R V b : ℝ) (hb : 0 < b)
    (hc : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hz : ∀ x y, distance g x y=0 ↔ x-y∈singularSet g) :
    IsCompact {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ∧
    {Z : LiftConfig N | (∀ i, ‖(Z i).1‖ ≤ R ∧ ‖(Z i).2‖ ≤ V) ∧
      ∀ i j : Fin N, i ≠ j → b ≤ distance g (Z i).1 (Z j).1} ⊆ {Z | distinct g Z} := by
  let K : Set (LiftConfig N) := {Z | (∀ i,‖(Z i).1‖≤R ∧ ‖(Z i).2‖≤V) ∧
    ∀ i j : Fin N,i≠j→b≤distance g (Z i).1 (Z j).1}
  change IsCompact K ∧ K⊆{Z | distinct g Z}
  have hX (i : Fin N) : Continuous (fun z : LiftConfig N=>(z i).1) :=
    continuous_fst.comp (continuous_apply i)
  have hV (i : Fin N) : Continuous (fun z : LiftConfig N=>(z i).2) :=
    continuous_snd.comp (continuous_apply i)
  have hdist (i j : Fin N) : Continuous (fun z : LiftConfig N=>distance g (z i).1 (z j).1) := by
    let Q : LiftConfig N→Pos×Pos := fun z=>((z i).1,(z j).1)
    have hQ : Continuous Q := (hX i).prodMk (hX j)
    change Continuous ((fun p : Pos×Pos=>distance g p.1 p.2) ∘ Q)
    exact hc.comp hQ
  have hdistClosed (i j : Fin N) : IsClosed {z : LiftConfig N | b≤distance g (z i).1 (z j).1} :=
    isClosed_le continuous_const (hdist i j)
  have hclosed : IsClosed K := by
    have he : K = (⋂ i : Fin N,{Z : LiftConfig N | ‖(Z i).1‖≤R} ∩ {Z : LiftConfig N | ‖(Z i).2‖≤V}) ∩
        ⋂ i : Fin N,⋂ j : Fin N,⋂ (_ : i≠j),{Z : LiftConfig N | b≤distance g (Z i).1 (Z j).1} := by
      ext z
      simp [K]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_iInter fun i=>(isClosed_le (hX i).norm continuous_const).inter (isClosed_le (hV i).norm continuous_const)
    · exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun (_ : i≠j)=>hdistClosed i j
  have hbounded : K⊆Metric.closedBall (0 : LiftConfig N) (max 0 (max R V)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr
    intro i
    rw [Prod.norm_def]
    exact max_le ((hz.1 i).1.trans ((le_max_left R V).trans (le_max_right _ _)))
      ((hz.1 i).2.trans ((le_max_right R V).trans (le_max_right _ _)))
  have hcompactBall : IsCompact (Metric.closedBall (0 : LiftConfig N) (max 0 (max R V))) :=
    isCompact_closedBall _ _
  have hcompact : IsCompact K := hcompactBall.of_isClosed_subset hclosed hbounded
  refine ⟨hcompact,?_⟩
  intro z hz' i j hij hcol
  have h0 := (hz (z i).1 (z j).1).mpr hcol
  exact (not_le_of_gt hb) (h0 ▸ hz'.2 i j hij)

/-- FC7: speed bound integrates to a bound on absolute lifted positions. -/
theorem fc_position_bound (g : Geometry) (s : Sign) {N : ℕ} (Z : LiftConfig N) (S : ℝ)
    (γ : ℝ → LiftConfig N) (h : TrajectoryOn g s Z S γ) (V : ℝ) (hV : ∀ t ∈ Icc 0 S, ∀ i, ‖(γ t i).2‖ ≤ V) :
    ∀ t ∈ Icc 0 S, ∀ i, ‖(γ t i).1‖ ≤ ‖(Z i).1‖ + t * V := by
  intro t ht i
  have hd (u : ℝ) (hu : u∈Icc 0 t) : HasDerivWithinAt (fun r=>(γ r i).1) (γ u i).2 (Icc 0 t) u :=
    by
      have hd : HasDerivWithinAt (fun r=>(γ r i).1) (γ u i).2 (Icc 0 S) u :=
        (hasDerivWithinAt_pi.mp (h.2.2.2 u ⟨hu.1,hu.2.trans ht.2⟩).2 i).fst
      exact hd.mono (Icc_subset_Icc le_rfl ht.2)
  have hh := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun u hu=>hV u ⟨hu.1,hu.2.trans ht.2⟩ i)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] at hh
  rw [h.2.1] at hh
  calc
    ‖(γ t i).1‖ = ‖(γ t i).1-(Z i).1+(Z i).1‖ := by rw [sub_add_cancel]
    _≤‖(γ t i).1-(Z i).1‖+‖(Z i).1‖ := norm_add_le _ _
    _≤_ := by linarith


/-- Exit criterion assembly. The only outstanding library inputs are
Green evenness and quantitative kernel bounds, and the two geometry
clauses on distance. The compact restart argument itself is unconditional. -/
theorem fc_finite_lifetime_close_of (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N)
    (hd : distinct g (fun i => lift g (Z i))) (hf : lifetime g s Z < ⊤)
    (hEven : ∀ x,green g (-x)=green g x)
    (hzero : ∀ x y,distance g x y=0↔x-y∈singularSet g)
    (hcont : Continuous (fun p : Pos×Pos=>distance g p.1 p.2))
    (hgreen : ∃ C : ℝ,0<C ∧ ∀ x∉singularSet g,|green g x|≤C*(1+(distance g x 0)⁻¹)) :
    ∀ b : ℝ, 0 < b → ∃ t : ℝ, survives g s t Z ∧
      ∃ i j : Fin N, i ≠ j ∧
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 < b := by
  intro b hb
  by_contra! hn
  have hsep (t : ℝ) (ht : survives g s t Z) (i j : Fin N) (hij : i≠j) :
      b≤distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 := hn t ht i j hij
  obtain ⟨C,hC,hCb⟩ := fc_velocity_bound_of g hg s hzero hgreen
  let A := hamLift g s (liftConfig g Z)+N*(C*(1+b⁻¹))
  let V := Real.sqrt (2*max 0 A)
  have hV0 : 0≤V := Real.sqrt_nonneg _
  have henergy (u : ℝ) (hu : survives g s u Z) :
      hamLift g s (liveLift g s u Z)=hamLift g s (liftConfig g Z) := by
    obtain ⟨hu0,S,huS,γ,hγ⟩ := hu
    rw [liveLift_eq_liftFlow,fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ u ⟨hu0,huS.le⟩ ⟨hu0,S,huS,γ,hγ⟩]
    exact fc_energy_const_of g hg s (liftConfig g Z) S γ hγ hEven u ⟨hu0,huS.le⟩
  have hV (u : ℝ) (hu : survives g s u Z) (i : Fin N) : ‖(liveLift g s u Z i).2‖≤V := by
    have hh := hCb N b hb (liveLift g s u Z) (hsep u hu)
    rw [henergy u hu] at hh
    have hi : ‖(liveLift g s u Z i).2‖^2/2≤A :=
      (Finset.single_le_sum (f:=fun j=>‖(liveLift g s u Z j).2‖^2/2) (fun _ _=>by positivity) (Finset.mem_univ i)).trans hh
    have hVsq : V^2=2*max 0 A := Real.sq_sqrt (by positivity)
    have hVs : ‖(liveLift g s u Z i).2‖^2≤V^2 := by
      rw [hVsq]
      linarith [le_max_right 0 A]
    nlinarith [norm_nonneg (liveLift g s u Z i).2]
  let L := (lifetime g s Z).toReal
  have hL0 : 0≤L := ENNReal.toReal_nonneg
  let R := (∑ i : Fin N,‖(liftConfig g Z i).1‖)+L*V
  have hR (u : ℝ) (hu : survives g s u Z) (i : Fin N) : ‖(liveLift g s u Z i).1‖≤R := by
    have huL : u<L := by
      have hh := (fb_survives_iff g s Z u hu.1).mp hu
      rwa [← ENNReal.ofReal_toReal hf.ne,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1] at hh
    have hsum : ‖(liftConfig g Z i).1‖≤∑ j : Fin N,‖(liftConfig g Z j).1‖ :=
      Finset.single_le_sum (f:=fun j=>‖(liftConfig g Z j).1‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ i)
    by_cases huz : u=0
    · subst u
      obtain ⟨_,S,hS,γ,hγ⟩ := hu
      have he : liveLift g s 0 Z=liftConfig g Z := by
        rw [liveLift_eq_liftFlow,fb_liftFlow_eq g hg s (liftConfig g Z) S γ hγ 0 ⟨le_rfl,hS.le⟩ ⟨le_rfl,S,hS,γ,hγ⟩]
        exact hγ.2.1
      rw [he]
      exact hsum.trans (le_add_of_nonneg_right (mul_nonneg hL0 hV0))
    · have hup : 0<u := lt_of_le_of_ne hu.1 (Ne.symm huz)
      have hγ := fb_trajectory_restrict g hg s N Z u hup hu
      have hV' (t : ℝ) (ht : t∈Icc 0 u) (j : Fin N) : ‖(liveLift g s t Z j).2‖≤V := by
        obtain ⟨_,S,huS,ψ,hψ⟩ := hu
        exact hV t ⟨ht.1,S,ht.2.trans_lt huS,ψ,hψ⟩ j
      have hh := fc_position_bound g s (liftConfig g Z) u (fun t=>liveLift g s t Z) hγ V hV' u ⟨hu.1,le_rfl⟩ i
      exact hh.trans (add_le_add hsum (mul_le_mul_of_nonneg_right huL.le hV0))
  obtain ⟨hc,hsub⟩ := fc_compact_set_of g N R V b hb hcont hzero
  obtain ⟨t,ht,htout⟩ := fc_exit g hg s Z hd hf _ hc hsub
  exact htout ⟨fun i=>⟨hR t ht i,hV t ht i⟩,hsep t ht⟩

end ThermalChaos.FlowProofs
