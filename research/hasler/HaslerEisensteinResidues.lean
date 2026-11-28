import HaslerBinaryCubic
import HaslerCubicWitness
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace HaslerEisensteinResidues
open NumberField IsCyclotomicExtension HaslerEisensteinCube
open HaslerBinaryCubic (N)

local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3:ℕ):ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n:=3) (K:=ℚ)

abbrev Class := Fin 6 × Fin 6

def residue (a b : ℕ) : Class := (Fin.ofNat 6 a,Fin.ofNat 6 b)

/-- The six rotations and sign choices for the coefficient pair (4,1). -/
def rotations : Finset Class := {(4,1),(2,5),(5,3),(1,3),(3,2),(3,4)}

def obstructed : Finset Class := Finset.univ.filter (fun c ↦ c∈rotations ∨ c.swap∈rotations)

def invertible : Finset Class := Finset.univ.filter (fun c ↦ (N c.1.val c.2.val).Coprime 6)

/-- In the coefficient algebra modulo six, the generator satisfies
η² = −1−η. Thus the norm test is precisely the unit test. -/
theorem invertible_iff_unit (c : Class) : c∈invertible ↔
    IsUnit (⟨(c.1.val:ZMod 6),(c.2.val:ZMod 6)⟩ : QuadraticAlgebra (ZMod 6) (-1) (-1)) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  simp only [invertible,Finset.mem_filter,Finset.mem_univ,true_and,←ZMod.isUnit_iff_coprime]
  suffices he : (N c.1.val c.2.val : ZMod 6)=_ by rw [he]
  rw [QuadraticAlgebra.norm_def]
  have h := congrArg (fun n : ℕ ↦ (n:ZMod 6)) (HaslerBinaryCubic.norm_add c.1.val c.2.val)
  push_cast at h
  dsimp only
  linear_combination h

/-- Exactly twelve of the eighteen invertible classes are detected. The
other six are the residue classes of the six Eisenstein units. -/
theorem class_certificate : obstructed ⊆ invertible ∧ invertible.card=18 ∧
    obstructed.card=12 ∧ invertible \ obstructed = {(0,1),(0,5),(1,0),(1,1),(5,0),(5,5)} := by
  decide

private theorem residue_norm (a b : ℕ) : N a b ≡ N (a%6) (b%6) [MOD 6] := by
  let A := a%6
  let B := b%6
  have ha : a≡A [MOD 6] := (Nat.mod_modEq a 6).symm
  have hb : b≡B [MOD 6] := (Nat.mod_modEq b 6).symm
  have h : N a b+a*b ≡ N A B+A*B [MOD 6] := by
    rw [HaslerBinaryCubic.norm_add,HaslerBinaryCubic.norm_add]
    exact (ha.pow 2).add (hb.pow 2)
  exact (ha.mul hb).add_right_cancel h

theorem coprime_six_iff (a b : ℕ) : (N a b).Coprime 6 ↔ residue a b ∈ invertible := by
  simp only [invertible,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Nat.Coprime
  exact (residue_norm a b).gcd_eq ▸ Iff.rfl

/-- Primitivity excludes inert prime factors and coprimality with six
excludes both small primes. -/
theorem prime_split {a b : ℕ} (hab : a.Coprime b) (hn : (N a b).Coprime 6) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ N a b) : q≠2 ∧ 3∣q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq6 : ¬q∣6 := fun h ↦ hq.not_dvd_one (hn.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hs := congrArg (fun n : ℕ ↦ (n:ZMod q)) (HaslerBinaryCubic.norm_add a b)
  push_cast at hs
  rw [hzero,zero_add] at hs
  have hB : (b:ZMod q)≠0 := by
    intro h
    have hA : (a:ZMod q)=0 := by rw [h] at hs; simpa using hs.symm
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hA) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    exact hq.not_dvd_one (hab.gcd_eq_one ▸ d)
  let z := -(a:ZMod q)/(b:ZMod q)
  have hp : z^2+z+1=0 := by dsimp [z]; field_simp; linear_combination -hs
  have hc : z^3=1 := by linear_combination (z-1)*hp
  have hz : z≠1 := by
    rintro hh
    apply hq6
    have hthree : (3:ZMod q)=0 := by linear_combination (norm := ring_nf) hp - (z+2)*hh
    exact ((ZMod.natCast_eq_zero_iff 3 q).mp hthree).trans (by decide)
  have ho : orderOf z=3 := (orderOf_eq_prime_iff (x:=z)).mpr ⟨hc,hz⟩
  have hz0 : z≠0 := by rintro h; simp [h] at hc
  exact ⟨fun h ↦ hq6 (h ▸ (by decide : 2∣6)),ho ▸ ZMod.orderOf_dvd_card_sub_one hz0⟩

private def Bad (x : 𝓞 K) : Prop := ∀ (u : (𝓞 K)ˣ) (β : 𝓞 K),
  x=(u:𝓞 K)*β → (2:𝓞 K)∣β-1 → (∃ n : ℤ,(3:𝓞 K)∣β-n) → False

private theorem unit_mul {x : 𝓞 K} (hx : Bad x) (v : (𝓞 K)ˣ) : Bad ((v:𝓞 K)*x) := by
  intro u β he h2 h3
  apply hx (v⁻¹*u) β _ h2 h3
  simpa [←mul_assoc] using congrArg (fun t : 𝓞 K ↦ (↑(v⁻¹):𝓞 K)*t) he

private theorem shift {x : 𝓞 K} (hx : Bad x) (t : 𝓞 K) : Bad (x+6*t) := by
  intro u β he h2 h3
  let δ := (↑(u⁻¹):𝓞 K)*t
  have hu : (u:𝓞 K)*δ=t := by simp [δ,←mul_assoc]
  apply hx u (β-6*δ)
  · linear_combination he+6*hu
  · have hd : (2:𝓞 K)∣6*δ := ⟨3*δ,by ring⟩
    convert dvd_sub h2 hd using 1; ring
  · obtain ⟨n,hn⟩ := h3
    have hd : (3:𝓞 K)∣6*δ := ⟨2*δ,by ring⟩
    exact ⟨n,by convert dvd_sub hn hd using 1; ring⟩

private theorem rotation_bad (c : Class) (hc : c∈rotations) :
    Bad ((c.1.val:𝓞 K)+(c.2.val:𝓞 K)*eta) := by
  let e : (𝓞 K)ˣ := ((zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have he : (e:𝓞 K)=eta := rfl
  have hr : eta^2+eta+1=0 := Rat.Three.eta_sq_add_eta_add_one (zeta_spec 3 ℚ K)
  have hr3 : eta^3=1 := (zeta_spec 3 ℚ K).toInteger_cube_eq_one
  have h : Bad (4+eta) := no_normalized_factorization 4 (by decide) (by decide)
  simp only [rotations,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using h
  · change Bad (2+5*eta)
    convert shift (unit_mul h (-1)) (1+eta) using 1; simp; ring
  · change Bad (5+3*eta)
    convert shift (unit_mul h e) 1 using 1
    rw [he]; linear_combination -hr
  · change Bad (1+3*eta)
    convert shift (unit_mul h (-e)) eta using 1
    rw [Units.val_neg,he]; linear_combination hr
  · change Bad (3+2*eta)
    convert shift (unit_mul h (e^2)) (1+eta) using 1
    rw [Units.val_pow_eq_pow_val,he]; linear_combination -4*hr - hr3
  · change Bad (3+4*eta)
    convert unit_mul h (-(e^2)) using 1
    rw [Units.val_neg,Units.val_pow_eq_pow_val,he]; linear_combination 4*hr + hr3

private theorem normalized_obstruction {a b : ℕ} (hc : residue a b ∈ rotations) :
    Bad ((a:𝓞 K)+(b:𝓞 K)*eta) := by
  have ha : (a:𝓞 K)=(↑(a%6):𝓞 K)+6*(↑(a/6):𝓞 K) := by exact_mod_cast (show a=a%6+6*(a/6) by omega)
  have hb : (b:𝓞 K)=(↑(b%6):𝓞 K)+6*(↑(b/6):𝓞 K) := by exact_mod_cast (show b=b%6+6*(b/6) by omega)
  have h := shift (rotation_bad (residue a b) hc) ((↑(a/6):𝓞 K)+(↑(b/6):𝓞 K)*eta)
  change Bad ((↑(a%6):𝓞 K)+(↑(b%6):𝓞 K)*eta+6*_) at h
  convert h using 1
  linear_combination ha+eta*hb

/-- For a primitive form in any of the twelve classes there is one
prime factor whose base-two order is divisible by three. -/
theorem witness {a b : ℕ} (hab : a.Coprime b) (hc : residue a b ∈ obstructed) :
    ∃ q : ℕ, q.Prime ∧ q∣N a b ∧ 3∣orderOf (2:ZMod q) := by
  have hn := (coprime_six_iff a b).mpr (class_certificate.1 hc)
  have hpos : 0<N a b := by
    by_contra! hh
    have he : N a b=0 := by omega
    simp [he] at hn
  obtain hl | hr := (Finset.mem_filter.mp hc).2
  · exact HaslerCubicWitness.witness hpos (fun _ hp hd ↦ prime_split hab hn hp hd)
      (HaslerBinaryCubic.eisenstein_dvd a b) (normalized_obstruction hl)
  · have hsym : N a b=N b a := by simp [HaslerBinaryCubic.N,Nat.add_comm,Nat.mul_comm]
    rw [hsym] at hn hpos ⊢
    exact HaslerCubicWitness.witness hpos (fun _ hp hd ↦ prime_split hab.symm hn hp hd)
      (HaslerBinaryCubic.eisenstein_dvd b a) (normalized_obstruction hr)

#print axioms class_certificate
#print axioms prime_split
#print axioms witness
end HaslerEisensteinResidues