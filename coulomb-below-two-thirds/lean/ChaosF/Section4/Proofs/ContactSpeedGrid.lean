module
public import ChaosF.Section4.Proofs.ContactSpeedTail
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section3.Proofs.MkDataB

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_mesh_preceding (T : ℝ) (N : ℕ) (hN : 2≤N) (hT : 0<T)
    (u : ℝ) (hu : u∈Icc 0 T) :
    ∃ s∈fdiffObsSet T N,s≤u ∧ u-s≤(N:ℝ)^(-10:ℝ) := by
  let d := (N:ℝ)^(-10:ℝ)
  have hd : 0<d := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  let k := ⌊u/d⌋₊
  have hk : (k:ℝ)*d≤u := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hu.1 hd.le))
  have hk' : u<((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨(k:ℝ)*d,fdiff_obs_mem T hN hT _ ?_,hk,by linarith⟩
  refine ⟨k,?_⟩
  rw [min_eq_right (hk.trans hu.2)]

theorem contact_velocity_cap {N : ℕ} (E : Env) (pad Cf cf : ℝ) (hE : E.Good pad Cf cf)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (hN : 2≤N) (i : Fin N)
    (s u : ℝ) (hsu : s≤u) :
    ‖(Z u i).2-(Z s i).2‖≤8*(N:ℝ)^2*(u-s) := by
  have hn : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn0 : (0:ℝ)<N := by linarith
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  have hεlo : (N:ℝ)⁻¹≤E.ε N := by
    unfold Env.ε coreRadius
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hE.beta.2])
  let A := fun w=>charge N • ∑ j∈Finset.univ.erase i,coreForce E.ζ (E.ε N) ((Z w i).1-(Z w j).1)
  have hder (w : ℝ) : HasDerivAt (fun w=>(Z w i).2) (A w) w := by
    have h1 : HasDerivAt (fun w=>Z w i) (newtonField E.ζ E.β (Z w) i) w :=
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N=>Phase) i).hasFDerivAt.comp_hasDerivAt w (hZ.2 w)
    have h2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w h1
    exact h2
  have hcap (w : ℝ) : ‖A w‖≤8*(N:ℝ)^2 := by
    calc
      _ ≤ 8/(E.ε N)^2 := mk_force_bound E.ζ hE.cut hε (by omega) (Z w) i
      _ ≤ 8/((N:ℝ)⁻¹)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hεlo 2)
      _ = _ := by field_simp
  have h := (convex_Icc s u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw=>(hder w).hasDerivWithinAt) (fun w hw=>hcap w)
    (show s∈Icc s u from ⟨le_rfl,hsu⟩) (show u∈Icc s u from ⟨hsu,le_rfl⟩)
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsu)] using h

theorem contact_mesh_velocity_small {N : ℕ} (E : Env) (pad Cf cf : ℝ) (hE : E.Good pad Cf cf)
    (Z : ℝ→Config N) (hZ : E.Solution Z) (hN : 2≤N) (i : Fin N)
    (s u : ℝ) (hsu : s≤u) (hmesh : u-s≤(N:ℝ)^(-10:ℝ)) :
    ‖(Z u i).2-(Z s i).2‖≤1/4 := by
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have hn0 : (0:ℝ)<N := by linarith
  refine (contact_velocity_cap E pad Cf cf hE Z hZ hN i s u hsu).trans ?_
  refine (mul_le_mul_of_nonneg_left hmesh (by positivity : 0≤8*(N:ℝ)^2)).trans ?_
  rw [show (N:ℝ)^2=(N:ℝ)^(2:ℝ) by norm_num, mul_assoc,←Real.rpow_add hn0,
    show (2:ℝ)+(-10)= -8 by norm_num]
  have hpow : (N:ℝ)^(-8:ℝ)≤(2:ℝ)^(-8:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by norm_num)
  refine (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans ?_
  norm_num [Real.rpow_neg,Real.rpow_natCast]

/-- Exponential speed test on the observation mesh controls the total
weighted high velocities at every intermediate physical time. -/
theorem contact_speed_grid_tests (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N≥N₀,2≤N →
      Tested (N:=N) E a 12 (fun Z te=>∀ u∈Icc 0 te,
        ∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),
          (1+‖(Z u i).2‖)≤C*likelihoodScale N) := by
  classical
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,1,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C,hC,n₁,htail⟩ := contact_speed_tail_proof T pad Cf cf a ha
  obtain ⟨n₂,hn₂⟩ := exists_nat_ge T
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge (Real.exp 2)
  refine ⟨2*C,by positivity,max 3 (max n₁ (max n₂ n₃)),?_⟩
  intro E hE hET N hN hN2
  have hTN : T≤N := hn₂.trans (by exact_mod_cast (show n₂≤N by omega))
  have hL : 2≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have h : (n₃:ℝ)≤N := by exact_mod_cast (show n₃≤N by omega)
    exact hn₃.trans (by linarith)
  have hL2 : 4≤logScale N^2 := by nlinarith
  let 𝒯 := fdiffObsSet T N
  have hTset (s : ℝ) (hs : s∈𝒯) : s∈Icc 0 T := fdiff_obs_inTime T hN2 hT s hs
  have hP (s : ℝ) (hs : s∈𝒯) := htail E.f (hET ▸ hE.data) N (by omega) hN2 s (hTset s hs)
  choose G hG hGs using hP
  let G' : ℝ→Set (Config N) := fun s=>if hs : s∈𝒯 then G s hs else Set.univ
  refine ⟨𝒯,G',fdiff_obs_card T N (by omega) hT hTN,?_ ,?_⟩
  · intro s hs
    rw [hET]
    refine ⟨hTset s hs,?_⟩
    unfold G'
    rw [dif_pos hs]
    exact hG s hs
  · intro te hte Z hZ hPass u hu
    have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te (hET ▸ hte))
    obtain ⟨s,hs,hsu,hd⟩ := contact_mesh_preceding T N hN2 hT u ⟨hu.1,hu.2.trans ht₀.2⟩
    have hGs' : Z s∈G s hs := by
      change s∈𝒯 at hs
      have h := hPass s hs (hsu.trans hu.2)
      unfold G' at h
      rw [dif_pos hs] at h
      exact h
    have htail' := hGs s hs (Z s) hGs'
    let A := Finset.univ.filter fun i : Fin N=>logScale N^2/2≤‖(Z u i).2‖
    have hsub : A⊆Finset.univ.filter fun i=>logScale N^2/4<‖(Z s i).2‖ := by
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := contact_mesh_velocity_small E pad Cf cf hE Z hZ hN2 i s u hsu hd
      have h3 := norm_sub_norm_le (Z u i).2 (Z s i).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
    calc
      _ ≤ ∑ i∈A,2*(1+‖(Z s i).2‖) := by
        apply Finset.sum_le_sum
        intro i hi
        have h2 := contact_mesh_velocity_small E pad Cf cf hE Z hZ hN2 i s u hsu hd
        have h3 := norm_sub_norm_le (Z u i).2 (Z s i).2
        linarith [norm_nonneg (Z s i).2]
      _ ≤ 2*C*likelihoodScale N := by
        rw [←Finset.mul_sum]
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _=>(add_nonneg (by norm_num : (0:ℝ)≤1) (norm_nonneg ((Z s i).2))))
        nlinarith [mul_le_mul_of_nonneg_left (hsum.trans htail') (by norm_num : (0:ℝ)≤2)]

end ChaosF.Proofs
