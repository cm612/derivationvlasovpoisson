module

public import RieszChaos.ProofsB.VarSup.PicardStep

/-! # Uniform bounds on the Picard derivatives at each fixed rank

Adapted from the InfoData estimates for PerturbPicardMajorants, VariantJointFirstRank, VariantJointHigherRank.
-/

@[expose] public section
namespace RieszChaos.ProofsB.VarSupPicard

section
open Set MeasureTheory
open scoped Interval
set_option maxHeartbeats 350000 in
theorem primitive_le_const {T B : ℝ} (_hT : 0≤T) (hB : 0≤B)
    (u : ℝ→ℝ) (hu : ContinuousOn u (Icc 0 T))
    (hb : ∀ t∈Icc 0 T,u t≤B) :
    ∀ t∈Icc 0 T,∫ r in 0..t,u r≤T*B := by
  intro t ht
  have H : ∫ r in 0..t,u r≤∫ r in 0..t,B := by
    exact intervalIntegral.integral_mono_on ht.1
      ((hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
      intervalIntegrable_const (fun r hr=>hb r ⟨hr.1,hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_right ht.2 hB)

set_option maxHeartbeats 350000 in
theorem first_majorant_algebra {T K C : ℝ} (hT : 0≤T) (hK : 0≤K) (hC : 0≤C)
    (u : ℝ→ℝ) (hu : ContinuousOn u (Icc 0 T)) (hun : ∀ t∈Icc 0 T,0≤u t) :
    let E := Real.exp ((1+K)*T)
    ∀ t∈Icc 0 T, max 1 ((1+∫ r in 0..t,1+C*u r)*Real.exp ((1+K)*t))≤
      1+E*(1+T)+(E*C)*∫ r in 0..t,u r := by
  dsimp only
  intro t ht
  let E := Real.exp ((1+K)*T)
  have hE : 0≤E := Real.exp_nonneg _
  have hI : IntervalIntegrable u volume 0 t := (hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hIn : 0≤∫ r in 0..t,u r := intervalIntegral.integral_nonneg ht.1
    (fun r hr=>hun r ⟨hr.1,hr.2.trans ht.2⟩)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul C),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,intervalIntegral.integral_const_mul]
  apply max_le
  · nlinarith [mul_nonneg hE (by linarith : 0≤1+T),mul_nonneg (mul_nonneg hE hC) hIn]
  · calc
      _ = (1+t+C*(∫ r in 0..t,u r))*Real.exp ((1+K)*t) := by ring
      _ ≤ (1+t+C*(∫ r in 0..t,u r))*E := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (show 0≤1+t+C*(∫ r in 0..t,u r) by linarith [ht.1,mul_nonneg hC hIn])
        exact mul_le_mul_of_nonneg_left ht.2 (by linarith)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 hE]

set_option maxHeartbeats 350000 in
theorem top_majorant_algebra {T L C : ℝ} (_hT : 0≤T) (hL : 0≤L) (hC : 0≤C)
    (u : ℝ→ℝ) (hu : ContinuousOn u (Icc 0 T)) (hun : ∀ t∈Icc 0 T,0≤u t) :
    let E := Real.exp (L*T)
    ∀ t∈Icc 0 T,(∫ r in 0..t,L*(1+(1+C*u r)))*Real.exp (L*t)≤
      (2*L*T)*E+(L*C*E)*∫ r in 0..t,u r := by
  dsimp only
  intro t ht
  let E := Real.exp (L*T)
  have hE : 0≤E := Real.exp_nonneg _
  have hI : IntervalIntegrable u volume 0 t := (hu.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hIn : 0≤∫ r in 0..t,u r := intervalIntegral.integral_nonneg ht.1
    (fun r hr=>hun r ⟨hr.1,hr.2.trans ht.2⟩)
  have he : (fun r=>L*(1+(1+C*u r)))=fun r=>2*L+(L*C)*u r := by funext r; ring
  rw [he,intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
  calc
    _ ≤ (t*(2*L)+(L*C)*(∫ r in 0..t,u r))*E := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL))
        (add_nonneg (mul_nonneg ht.1 (by positivity : 0≤2*L)) (mul_nonneg (mul_nonneg hL hC) hIn))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (by positivity : 0≤2*L) hE)]

end

section
open Set MeasureTheory
open scoped ContDiff Interval
namespace JointPicard

set_option maxHeartbeats 350000 in
theorem uniform_first_rank {α : ℝ} (hα : 2 < α ∧ α < 3) {J : ℕ} (hJ : 1≤J) {T R K A : ℝ} (hT : 0≤T) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) :
    ∃ D : ℝ,1≤D ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : JointPicard J ell T R K A α s) n,
      P.DensityReg n 1 ∧ P.PathReg n 1 ∧
      (∀ j≤1,P.DensityBound n j (fun _=>D)) ∧ P.PathBound n 1 (fun _=>D) := by
  obtain ⟨Z,hZ,hzero⟩ := uniform_zero_bound (J:=J) (K:=K) hT hR hA
  obtain ⟨C,hC,hfield⟩ := field_step hα 1
  obtain ⟨B,hB,htransport⟩ := transport_first (J:=J) (K:=K) (A:=A) hT hR hJ
  let E := Real.exp ((1+K)*T)
  let U := 1+E*(1+T)
  let V := E*C
  let W := B^10*A
  let A₀ := A+W*U+1
  let K₀ := W*V
  have hE : 0≤E := Real.exp_nonneg _
  have hU : 0≤U := by unfold U; positivity
  have hV : 0≤V := mul_nonneg hE hC
  have hW : 0≤W := mul_nonneg (pow_nonneg hB _) hA
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have hK₀ : 0≤K₀ := mul_nonneg hW hV
  obtain ⟨u,huc,hun,hu0,hus,hub⟩ := picard_primitive_bound hT hA₀ hK₀
  let Q := A₀*Real.exp (2*K₀*T)
  have hQ : 0≤Q := by unfold Q; positivity
  have hQb (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : u n t≤Q :=
    (hub n t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0≤2*K₀))) hA₀)
  let D := 1+Z+Q+U+V*T*Q
  have hD : 1≤D := by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨D,hD,?_⟩
  intro ell s P
  let b := fun n j t=>if j=0 then Z else u n t
  have hbnon (n j : ℕ) (hj : j≤1) (t : ℝ) (ht : t∈Icc 0 T) : 0≤b n j t := by
    by_cases he : j=0 <;> simp [b,he,hZ,hun n t ht]
  have Hstep (n : ℕ) (hreg : P.DensityReg n 1) (hb : P.DensityBound n 1 (u n)) :
      P.PathReg n 1 ∧ P.DensityReg (n+1) 1 ∧
      P.PathBound n 1 (fun t=>U+V*∫ r in 0..t,u n r) ∧ P.DensityBound (n+1) 1 (u (n+1)) := by
    have hb0 (j : ℕ) (hj : j≤1) : P.DensityBound n j (b n j) := by
      rcases Nat.eq_zero_or_pos j with rfl|hj0
      · simpa [b] using hzero P n
      · have he : j=1 := by omega
        subst j
        simpa [b] using hb
    have hglob (j : ℕ) (hj : j≤1) : P.DensityBound n j (fun _=>Z+Q) :=
      P.density_bound_mono (hb0 j hj) (fun t ht=>by
        by_cases he : j=0
        · simp [b,he,hQ]
        · simpa only [b,ite_eq_right he] using (hQb n t ht).trans (le_add_of_nonneg_left hZ))
    obtain ⟨hpath,hnreg⟩ := P.rank_reg n 1 le_rfl hJ hreg (Z+Q) (add_nonneg hZ hQ) hglob
    obtain ⟨hF,hFc,_,_,hFb⟩ := hfield P n (Z+Q) (add_nonneg hZ hQ) hreg hglob
      (b n) (hbnon n) hb0
    have ha : ContinuousOn (fun t=>1+C*u n t) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (huc n))
    have han (t : ℝ) (ht : t∈Icc 0 T) : 0≤1+C*u n t :=
      add_nonneg zero_le_one (mul_nonneg hC (hun n t ht))
    have hp := P.first_path_bound n (fun t=>1+C*u n t) ha han hpath hF hFc
      (fun t q hq=>by simpa [b] using (hFb 1 le_rfl le_rfl t q hq).1)
    have hpb : P.PathBound n 1 (fun t=>U+V*∫ r in 0..t,u n r) :=
      P.path_bound_mono hp (first_majorant_algebra hT hK hC (u n) (huc n) (hun n))
    have ht' := htransport P n _ hpath hpb
    refine ⟨hpath,hnreg,hpb,?_⟩
    apply P.density_bound_mono ht'
    intro t ht
    rw [hus]
    change W*(U+V*∫ r in 0..t,u n r)≤A₀+K₀*∫ r in 0..t,u n r
    unfold K₀ A₀
    nlinarith [hA]
  have hall (n : ℕ) : P.DensityReg n 1 ∧ P.DensityBound n 1 (u n) := by
    induction n with
    | zero =>
      refine ⟨P.initial_reg 1 hJ,?_⟩
      apply P.density_bound_mono (P.initial_bound 1 hJ)
      intro t ht
      rw [hu0]; unfold A₀
      linarith [mul_nonneg hW hU]
    | succ n ih =>
      obtain ⟨_,h1,_,h2⟩ := Hstep n ih.1 ih.2
      exact ⟨h1,h2⟩
  intro n
  obtain ⟨hr,_,hp,_⟩ := Hstep n (hall n).1 (hall n).2
  refine ⟨(hall n).1,hr,?_,?_⟩
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · exact P.density_bound_mono (hzero P n) (fun _ _=>by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ])
    · have he : j=1 := by omega
      subst j
      exact P.density_bound_mono (hall n).2 (fun t ht=>(hQb n t ht).trans (by unfold D; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]))
  · apply P.path_bound_mono hp
    intro t ht
    have H := primitive_le_const hT hQ (u n) (huc n) (hQb n) t ht
    calc
      _ ≤ U+V*(T*Q) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hV)
      _ ≤ D := by unfold D; nlinarith

set_option maxHeartbeats 350000 in
theorem uniform_higher_rank {α : ℝ} (hα : 2 < α ∧ α < 3) {J : ℕ} {T R K A : ℝ} (hT : 0≤T) (hR : 0≤R) (_hK : 0≤K) (hA : 0≤A)
    (k : ℕ) (hk : 2≤k) (hk4 : k≤J)
    (D₀ : ℝ) (hD₀ : 1≤D₀)
    (hprev : ∀ {ell : ℕ} {s : Set (ParameterSpace ell)} (P : JointPicard J ell T R K A α s) n,
      P.DensityReg n (k-1) ∧ P.PathReg n (k-1) ∧
      (∀ j≤k-1,P.DensityBound n j (fun _=>D₀)) ∧
      ∀ j : ℕ,1≤j→j≤k-1→P.PathBound n j (fun _=>D₀)) :
    ∃ D : ℝ,1≤D ∧ ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : JointPicard J ell T R K A α s) n,
      P.DensityReg n k ∧ P.PathReg n k ∧
      (∀ j≤k,P.DensityBound n j (fun _=>D)) ∧
      ∀ j : ℕ,1≤j→j≤k→P.PathBound n j (fun _=>D) := by
  obtain ⟨C,hC,hfield⟩ := field_step hα k
  let D := 1+A+D₀+C*D₀
  have hD : 1≤D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0≤D₀)]
  have hAD : A≤D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0≤D₀)]
  have hDle : D₀≤D := by unfold D; nlinarith [mul_nonneg hC (by linarith : 0≤D₀)]
  have hDfield : 1+C*D₀≤D := by unfold D; linarith
  obtain ⟨B,hB,htransport⟩ := transport_top (J:=J) (K:=K) hT hR k hk hk4 D hD hAD
  let L := (Fintype.card (OrderedFinpartition k):ℝ)*D^(k+1)
  let E := Real.exp (L*T)
  let U := 2*L*T*E
  let V := L*C*E
  let W := B^10*L
  let A₀ := A+W*(1+U+A)+1
  let K₀ := W*V
  have hL : 0≤L := by unfold L; positivity
  have hE : 0≤E := Real.exp_nonneg _
  have hU : 0≤U := by unfold U; positivity
  have hV : 0≤V := by unfold V; positivity
  have hW : 0≤W := mul_nonneg (pow_nonneg hB _) hL
  have hA₀ : 0≤A₀ := by unfold A₀; positivity
  have hK₀ : 0≤K₀ := mul_nonneg hW hV
  obtain ⟨u,huc,hun,hu0,hus,hub⟩ := picard_primitive_bound hT hA₀ hK₀
  let Q := A₀*Real.exp (2*K₀*T)
  have hQ : 0≤Q := by unfold Q; positivity
  have hQb (n : ℕ) (t : ℝ) (ht : t∈Icc 0 T) : u n t≤Q :=
    (hub n t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0≤2*K₀))) hA₀)
  let D' := 1+D₀+Q+U+V*T*Q
  have hD' : 1≤D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨D',hD',?_⟩
  intro ell s P
  let b := fun n j t=>if j=k then u n t else D₀
  have hbnon (n j : ℕ) (hj : j≤k) (t : ℝ) (ht : t∈Icc 0 T) : 0≤b n j t := by
    by_cases he : j=k
    · simp [b,he,hun n t ht]
    · simp [b,he,show 0≤D₀ by linarith]
  have hlo (n : ℕ) (j : ℕ) (hj : 1≤j) (hjk : j<k) : P.PathBound n j (fun _=>D) :=
    P.path_bound_mono ((hprev P n).2.2.2 j hj (by omega)) (fun _ _=>hDle)
  have Hstep (n : ℕ) (hreg : P.DensityReg n k) (hb : P.DensityBound n k (u n)) :
      P.PathReg n k ∧ P.DensityReg (n+1) k ∧
      P.PathBound n k (fun t=>U+V*∫ r in 0..t,u n r) ∧ P.DensityBound (n+1) k (u (n+1)) := by
    have hb0 (j : ℕ) (hj : j≤k) : P.DensityBound n j (b n j) := by
      by_cases he : j=k
      · subst j
        simpa [b] using hb
      · simpa [b,he] using (hprev P n).2.2.1 j (by omega)
    have hglob (j : ℕ) (hj : j≤k) : P.DensityBound n j (fun _=>D₀+Q) :=
      P.density_bound_mono (hb0 j hj) (fun t ht=>by
        by_cases he : j=k
        · simpa only [b,ite_eq_left he] using (hQb n t ht).trans (le_add_of_nonneg_left (by linarith : 0≤D₀))
        · simp [b,he,hQ])
    obtain ⟨hpath,hnreg⟩ := P.rank_reg n k (by omega) hk4 hreg (D₀+Q)
      (add_nonneg (by linarith) hQ) hglob
    obtain ⟨_,_,hF,hFc,hFb⟩ := hfield P n (D₀+Q) (add_nonneg (by linarith) hQ) hreg hglob
      (b n) (hbnon n) hb0
    have ha : ContinuousOn (fun t=>1+C*u n t) (Icc 0 T) :=
      continuousOn_const.add (continuousOn_const.mul (huc n))
    have han (t : ℝ) (ht : t∈Icc 0 T) : 0≤1+C*u n t :=
      add_nonneg zero_le_one (mul_nonneg hC (hun n t ht))
    have hflo (j : ℕ) (hj : 1≤j) (hjk : j<k) (t : ℝ) (q : ParameterSpace ell×Phase) (hq : q.1∈s) :
        ‖iteratedFDeriv ℝ j (P.fullField n t) q‖≤D := by
      have H := (hFb j hjk.le hj t q hq).2
      simp only [b,ite_eq_right (show j≠k by omega)] at H
      exact H.trans hDfield
    have hp := P.top_path_bound n k hk D hD (fun t=>1+C*u n t) ha han hpath hF hFc
      (hlo n) hflo (fun t q hq=>by simpa [b] using (hFb k le_rfl (by omega) t q hq).2)
    have hpb : P.PathBound n k (fun t=>U+V*∫ r in 0..t,u n r) :=
      P.path_bound_mono hp (top_majorant_algebra hT hL hC (u n) (huc n) (hun n))
    have ht' := htransport P n _ hpath (hlo n) hpb
    refine ⟨hpath,hnreg,hpb,?_⟩
    apply P.density_bound_mono ht'
    intro t ht
    rw [hus]
    change W*(1+(U+V*∫ r in 0..t,u n r)+A)≤A₀+K₀*∫ r in 0..t,u n r
    unfold A₀ K₀
    nlinarith [hA]
  have hall (n : ℕ) : P.DensityReg n k ∧ P.DensityBound n k (u n) := by
    induction n with
    | zero =>
      refine ⟨P.initial_reg k hk4,?_⟩
      apply P.density_bound_mono (P.initial_bound k hk4)
      intro t ht
      rw [hu0]; unfold A₀
      linarith [mul_nonneg hW (by linarith : 0≤1+U+A)]
    | succ n ih =>
      obtain ⟨_,h1,_,h2⟩ := Hstep n ih.1 ih.2
      exact ⟨h1,h2⟩
  intro n
  obtain ⟨hr,_,hp,_⟩ := Hstep n (hall n).1 (hall n).2
  have hD₀' : D₀≤D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  have hQ' : Q≤D' := by unfold D'; nlinarith [mul_nonneg (mul_nonneg hV hT) hQ]
  refine ⟨(hall n).1,hr,?_,?_⟩
  · intro j hj
    by_cases he : j=k
    · subst j
      exact P.density_bound_mono (hall n).2 (fun t ht=>(hQb n t ht).trans hQ')
    · exact P.density_bound_mono ((hprev P n).2.2.1 j (by omega)) (fun _ _=>hD₀')
  · intro j hj hjk
    by_cases he : j=k
    · subst j
      apply P.path_bound_mono hp
      intro t ht
      have H := primitive_le_const hT hQ (u n) (huc n) (hQb n) t ht
      calc
        _ ≤ U+V*(T*Q) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hV)
        _ ≤ D' := by unfold D'; nlinarith
    · exact P.path_bound_mono ((hprev P n).2.2.2 j hj (by omega)) (fun _ _=>hD₀')

set_option maxHeartbeats 350000 in
theorem uniform_order_rank {α : ℝ} (hα : 2 < α ∧ α < 3) {J : ℕ} (hJ : 1≤J) {T R K A : ℝ}
    (hT : 0≤T) (hR : 0≤R) (hK : 0≤K) (hA : 0≤A) :
    ∀ k,1≤k→k≤J→∃ D : ℝ,1≤D ∧
      ∀ {ell : ℕ} {s : Set (ParameterSpace ell)}
      (P : JointPicard J ell T R K A α s) n,
      P.DensityReg n k ∧ P.PathReg n k ∧
      (∀ j≤k,P.DensityBound n j (fun _=>D)) ∧
      ∀ j : ℕ,1≤j→j≤k→P.PathBound n j (fun _=>D) := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro hk hkJ
    by_cases he : k=0
    · subst k
      obtain ⟨D,hD,H⟩ := uniform_first_rank hα hJ hT hR hK hA
      refine ⟨D,hD,?_⟩
      intro ell s P n
      obtain ⟨hr,hp,hd,hb⟩ := H P n
      refine ⟨hr,hp,hd,?_⟩
      intro j hj hj1
      have he : j=1 := by omega
      subst j
      exact hb
    · obtain ⟨D,hD,H⟩ := ih (by omega) (by omega)
      apply uniform_higher_rank hα hT hR hK hA (k+1) (by omega) hkJ D hD
      intro ell s P n
      simpa using H P n

end JointPicard

end

end RieszChaos.ProofsB.VarSupPicard
