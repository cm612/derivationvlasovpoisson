module
public import ThermalChaos.Paths.Force.Basic

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

noncomputable def Aterm (g : Geometry) (d : ℝ) (x y : Position g) : ℝ :=
  if d≤distance g x.val y.val then (distance g x.val y.val)^(-2:ℝ) else 0

theorem Aterm_nonneg (g : Geometry) (d : ℝ) (x y : Position g) : 0≤Aterm g d x y := by
  unfold Aterm
  split
  · have hd : 0≤distance g x.val y.val := by cases g <;> unfold distance <;> positivity
    positivity
  · exact le_rfl

theorem Aterm_symm (g : Geometry) (d : ℝ) (x y : Position g) : Aterm g d x y=Aterm g d y x := by
  unfold Aterm
  rw [GreenProofs.gf_symm g x.val y.val]

theorem forceKernel_A_bound (g : Geometry) (hg : ValidGeometry g) :
    ∃ K : ℝ,0<K ∧ ∀ d>0,∀ x y : Position g,
      ‖forceKernel g d x y‖≤K*(1+Aterm g d x y) := by
  obtain ⟨K,hK,hb⟩ := force_green_norm g hg
  refine ⟨K,hK,fun d hd x y=>?_⟩
  unfold forceKernel Aterm
  split
  · rename_i hxy
    exact hb _ _ (hd.trans_le hxy)
  · simp;positivity

noncomputable def forceRow (g : Geometry) (ρ : Position g→ℝ) {N : ℕ}
    (X : Fin N→Position g) (i : Fin N) : Pos :=
  q N • ∑ j∈Finset.univ.filter (fun j=>j≠i),forceKernel g (q N) (X i) (X j) -
    gradient (potential g ρ) (X i).val

theorem forceRow_bound (g : Geometry) (ρ : Position g→ℝ) {N : ℕ} (hN : 2≤N)
    (K C : ℝ) (hK : 0<K) (hC : 0<C)
    (hb : ∀ x y : Position g,‖forceKernel g (q N) x y‖≤K*(1+Aterm g (q N) x y))
    (hc : ∀ x : Pos,‖gradient (potential g ρ) x‖≤C)
    (X : Fin N→Position g) (i : Fin N) :
    ‖forceRow g ρ X i‖≤K*(1+Aforce g X i)+C := by
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  unfold forceRow
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hc _))
  rw [norm_smul,Real.norm_of_nonneg hq.le]
  calc
    _≤q N*∑ j∈Finset.univ.filter (fun j=>j≠i),‖forceKernel g (q N) (X i) (X j)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq.le
    _≤q N*∑ j∈Finset.univ.filter (fun j=>j≠i),K*(1+Aterm g (q N) (X i) (X j)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _=>hb _ _) hq.le
    _≤K*(1+Aforce g X i) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      have hcard : ((Finset.univ.filter (fun j : Fin N=>j≠i)).card:ℝ)≤N := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
      have he : Aforce g X i=q N*∑ j∈Finset.univ.filter (fun j=>j≠i),Aterm g (q N) (X i) (X j) := rfl
      rw [he]
      nlinarith [mul_nonneg (mul_nonneg hq.le hK.le) (sub_nonneg.mpr hcard)]

theorem forceRow_update_other (g : Geometry) (ρ : Position g→ℝ) {N : ℕ}
    (X : Fin N→Position g) (i j : Fin N) (hij : j≠i) (y : Position g) :
    forceRow g ρ X j-forceRow g ρ (Function.update X i y) j=
      q N • (forceKernel g (q N) (X j) (X i)-forceKernel g (q N) (X j) y) := by
  classical
  unfold forceRow
  rw [Function.update_of_ne hij]
  have hi : i∈Finset.univ.filter (fun l : Fin N=>l≠j) := by simp [hij.symm]
  rw [←Finset.sum_erase_add _ _ hi,←Finset.sum_erase_add _ _ hi]
  have he : ∑ l∈(Finset.univ.filter (fun l : Fin N=>l≠j)).erase i,
      forceKernel g (q N) (X j) (Function.update X i y l)=
      ∑ l∈(Finset.univ.filter (fun l : Fin N=>l≠j)).erase i,forceKernel g (q N) (X j) (X l) := by
    exact Finset.sum_congr rfl fun l hl=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [he,Function.update_self,smul_sub,smul_add,smul_add]
  abel

theorem force_replacement_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      ∀ (X : Fin N → Position g) (i : Fin N) (y : Position g),
        |Yforce g ρ (q N) X - Yforce g ρ (q N) (Function.update X i y)| ≤
          C * q N * (1 + Aforce g X i + Aforce g (Function.update X i y) i) := by
  classical
  obtain ⟨K,hK,hb⟩ := forceKernel_A_bound g hg
  obtain ⟨B,hB,hgrad⟩ := EquilibriumProofs.pb_force_bound g hg Cρ hCρ
  refine ⟨4*K+2*B,by positivity,?_⟩
  intro ρ hρ N hN X i y
  let X' := Function.update X i y
  have hq : 0<q N := by unfold q;positivity
  have hNq : q N*(N:ℝ)=1 := by unfold q;field_simp
  have hpot (x : Pos) : ‖gradient (potential g ρ) x‖≤B := by rw [(gradPotential_eq g hg Cρ hCρ ρ hρ x).gradient];exact hgrad ρ hρ x
  let D := fun j : Fin N=>|‖forceRow g ρ X j‖-‖forceRow g ρ X' j‖|
  have hdself : D i≤K*(1+Aforce g X i)+B+(K*(1+Aforce g X' i)+B) := by
    have h1 := forceRow_bound g ρ hN K B hK hB (hb _ hq) hpot X i
    have h2 := forceRow_bound g ρ hN K B hK hB (hb _ hq) hpot X' i
    unfold D
    have hh : |‖forceRow g ρ X i‖-‖forceRow g ρ X' i‖|≤‖forceRow g ρ X i‖+‖forceRow g ρ X' i‖ := by
      simpa [abs_of_nonneg (norm_nonneg _)] using abs_sub_le ‖forceRow g ρ X i‖ 0 ‖forceRow g ρ X' i‖
    exact hh.trans (add_le_add h1 h2)
  have hdother (j : Fin N) (hj : j≠i) :
      D j≤q N*K*(2+Aterm g (q N) (X i) (X j)+Aterm g (q N) (X' i) (X' j)) := by
    unfold D
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [forceRow_update_other g ρ X i j hj y,norm_smul,Real.norm_of_nonneg hq.le]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hq.le
    have h1 := hb _ hq (X j) (X i)
    have h2 := hb _ hq (X j) y
    rw [Aterm_symm] at h1 h2
    have he1 : X' i=y := Function.update_self _ _ _
    have he2 : X' j=X j := Function.update_of_ne hj _ _
    rw [he1,he2]
    linarith
  have hsum : ∑ j∈Finset.univ.erase i,D j≤K*(2+Aforce g X i+Aforce g X' i) := by
    have h := Finset.sum_le_sum (s:=Finset.univ.erase i) fun j hj=>hdother j (Finset.ne_of_mem_erase hj)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
    have he : Finset.univ.erase i=Finset.univ.filter (fun j : Fin N=>j≠i) := by ext j;simp [ne_comm]
    rw [he] at h
    have hcard : ((Finset.univ.filter (fun j : Fin N=>j≠i)).card:ℝ)≤N := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    change _≤K*(2+(q N*∑ j∈Finset.univ.filter (fun j=>j≠i),Aterm g (q N) (X i) (X j))+
      (q N*∑ j∈Finset.univ.filter (fun j=>j≠i),Aterm g (q N) (X' i) (X' j)))
    rw [he]
    nlinarith [mul_nonneg (mul_nonneg hq.le hK.le) (sub_nonneg.mpr hcard)]
  have hA (Y : Fin N→Position g) : 0≤Aforce g Y i := by
    change 0≤q N*∑ j∈Finset.univ.filter (fun j=>j≠i),Aterm g (q N) (Y i) (Y j)
    exact mul_nonneg hq.le (Finset.sum_nonneg fun j _=>Aterm_nonneg _ _ _ _)
  change |q N*(∑ j,‖forceRow g ρ X j‖)-q N*(∑ j,‖forceRow g ρ X' j‖)|≤_
  rw [←mul_sub,abs_mul,abs_of_nonneg hq.le,←Finset.sum_sub_distrib]
  calc
    _≤q N*∑ j,D j := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq.le
    _=q N*((∑ j∈Finset.univ.erase i,D j)+D i) := by rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _≤q N*(K*(2+Aforce g X i+Aforce g X' i)+(K*(1+Aforce g X i)+B+(K*(1+Aforce g X' i)+B))) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum hdself) hq.le
    _≤_ := by nlinarith [mul_nonneg hq.le (mul_nonneg hK.le (hA X)),mul_nonneg hq.le (mul_nonneg hK.le (hA X')),
      mul_nonneg hq.le (mul_nonneg hB.le (hA X)),mul_nonneg hq.le (mul_nonneg hB.le (hA X'))]

end ThermalChaos.PathsProofs
