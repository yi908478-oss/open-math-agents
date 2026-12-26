import OMAReductions.R_mo_404618_R2_H1_R2

-- Step mo-404618.R2.H1.R2.H2
-- Credit: @yi908478-oss
-- Credit: @kumagi for the reduction, mask and two-front criterion
-- Source: https://mathoverflow.net/questions/404618/oscillator-in-langtons-ant
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/375153

/-!
For the 246 offsets selected by the mask, certify a 104-step translation.
We sometimes wait a few cycles so that the black sets agree on a whole
translated half-plane. The quadrant used by the reduction lies inside
that half-plane. The path check still uses both inequalities of the
actual quadrant, including at the initial departure.

We put the cutting coordinate on the row axis of a bit board, using a
shear in the other coordinate to reduce the width. The model checks
the reserved column and guards against natural-number underflow.
For three long paths the kernel checks intermediate boards, headings,
positions and guard values before continuing from them.
The final comparison works one row at a time with zero padding, so it
also checks for extra black cells on either side and beyond the board.
-/

namespace TwoFront
abbrev Cell := Int × Int
abbrev Color := Cell → Bool
structure Head where
  pos : Cell
  dir : Cell

structure State where
  board : Color
  ant : Bool → Head

def add (p q : Cell) : Cell := (p.1 + q.1, p.2 + q.2)
def flip (b : Color) (p : Cell) : Color := fun q => if q = p then !(b q) else b q

def advance (b : Color) (a : Head) : Head :=
  let d := if b a.pos then (-a.dir.2, a.dir.1) else (a.dir.2, -a.dir.1)
  ⟨add a.pos d, d⟩

def step (s : State) : State :=
  ⟨flip (flip s.board (s.ant false).pos) (s.ant true).pos,
    fun i => advance s.board (s.ant i)⟩

def run (s : State) : Nat → State
  | 0 => s
  | t+1 => step (run s t)

theorem run_add (s : State) (m n : Nat) : run s (m+n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, run, run, ih]

theorem same_state (s t : State) :
    s = t ↔ s.board = t.board ∧ s.ant false = t.ant false ∧ s.ant true = t.ant true := by
  constructor
  · intro h
    subst t
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hb,hf,ht⟩
    have ha : s.ant = t.ant := by
      funext i
      cases i
      · exact hf
      · exact ht
    cases s
    cases t
    simp only at ha hb
    rw [ha,hb]

def initial (p q : Cell) : State :=
  ⟨fun _ => false, fun i => ⟨if i then q else p, (0,1)⟩⟩

def shift (a : Head) (v : Cell) : Head := ⟨add a.pos v, a.dir⟩

theorem add_cancel (p q v : Cell) : add p v = add q v ↔ p = q := by
  cases p; cases q; simp [add]

end TwoFront

namespace TwoFront.Axis

/-- false selects x, true selects y. -/
def coord (yAxis : Bool) (p : Cell) : Int := if yAxis then p.2 else p.1

/-- false uses sign +1, true uses sign -1. -/
def level (yAxis negative : Bool) (p : Cell) : Int :=
  if negative then -(coord yAxis p) else coord yAxis p

theorem coord_add (y : Bool) (p q : Cell) :
    coord y (add p q) = coord y p + coord y q := by cases y <;> rfl

structure Plane where
  negative : Bool
  cut : Int
  drift : Cell

structure Pair where
  yAxis : Bool
  left : Plane
  right : Plane

def side (a : Pair) (i : Bool) : Plane := if i then a.right else a.left

def inside (a : Pair) (i : Bool) (p : Cell) : Bool :=
  decide ((side a i).cut ≤ level a.yAxis (side a i).negative p)

def Valid (a : Pair) : Prop :=
  a.left.drift.1 ≠ 0 ∧
  level a.yAxis a.left.negative a.left.drift = 2 ∧
  level a.yAxis a.right.negative a.right.drift = 2 ∧
  ((a.left.drift = a.right.drift ∧ a.left.negative = a.right.negative ∧
     a.left.cut = a.right.cut) ∨
    (a.left.negative ≠ a.right.negative ∧ 0 < a.left.cut + a.right.cut))

instance (a : Pair) : Decidable (Valid a) := by unfold Valid; infer_instance

/-- The row direction is always positive, independently of the normal.
The origin offset is added before choosing the row and column axes. -/
def index (yAxis : Bool) (ox oy : Nat) (p : Cell) : Int :=
  if yAxis then p.2 + (oy : Int) else p.1 + (ox : Int)

def pixel (yAxis : Bool) (ox oy w B : Nat) (p : Cell) : Bool :=
  let row := index yAxis ox oy p
  let col := index (!yAxis) ox oy p
  if 0 ≤ row ∧ 0 ≤ col ∧ col < (w : Int) then B.testBit (row.toNat * w + col.toNat)
  else false

def rowAt (w B : Nat) (r : Int) : Nat :=
  if 0 ≤ r then (B >>> (r.toNat * w)) &&& ((1 <<< w) - 1) else 0

def atCol (line : Nat) (c : Int) : Bool :=
  if 0 ≤ c then line.testBit c.toNat else false

theorem pixel_row (y : Bool) (ox oy w B : Nat) (p : Cell) :
    pixel y ox oy w B p =
    atCol (rowAt w B (index y ox oy p)) (index (!y) ox oy p) := by
  simp only [pixel, atCol, rowAt, Nat.shiftLeft_eq, Nat.one_mul]
  split
  · rename_i hx
    rw [if_pos hx.2.1, if_pos hx.1, Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        decide_eq_true (by omega : (index (!y) ox oy p).toNat < w)]
    rfl
  · split
    · split
      · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
            decide_eq_false (by omega : ¬ (index (!y) ox oy p).toNat < w)]
        rfl
      · rw [Nat.zero_testBit]
    · rfl

theorem below (w B : Nat) {r : Int} (hr : r < 0) : rowAt w B r = 0 := by
  simp [rowAt, show ¬ 0 ≤ r by omega]

theorem above {w B height : Nat} {r : Int}
    (hb : B >>> (height*w) = 0) (hr : (height : Int) ≤ r) : rowAt w B r = 0 := by
  have h := Nat.mul_le_mul_right w (show height ≤ r.toNat by omega)
  have rewriteIdx : r.toNat*w = height*w + (r.toNat*w - height*w) := by omega
  unfold rowAt
  rw [if_pos (by omega : 0 ≤ r), rewriteIdx, Nat.shiftRight_add, hb,
      Nat.zero_shiftRight, Nat.zero_and]

theorem shifted (line n : Nat) (c : Int) :
    atCol (line <<< n) (c + (n : Int)) = atCol line c := by
  unfold atCol
  split
  · rw [Nat.testBit_shiftLeft]
    split
    · rw [decide_eq_true (by omega : (c + (n : Int)).toNat ≥ n),
          show (c + (n : Int)).toNat - n = c.toNat by omega]
      rfl
    · rw [decide_eq_false (by omega : ¬ (c + (n : Int)).toNat ≥ n)]
      rfl
  · rw [if_neg (by omega : ¬ 0 ≤ c)]

/-- Compare two unbounded rows after translation without allowing a bit
to wrap around a row boundary. The equality includes white padding. -/
def sameRow (u v : Nat) (dc : Int) : Bool :=
  (u <<< dc.toNat) == (v <<< (-dc).toNat)

theorem sameRow_spec {u v : Nat} {dc : Int} (h : sameRow u v dc = true) (c : Int) :
    atCol v (c+dc) = atCol u c := by
  have eq : u <<< dc.toNat = v <<< (-dc).toNat := by simpa [sameRow] using h
  rw [← shifted v (-dc).toNat (c+dc), ← shifted u dc.toNat c, eq,
    show c+dc+((-dc).toNat : Int) = c + (dc.toNat : Int) by omega]

theorem index_add (y : Bool) (ox oy : Nat) (p q : Cell) :
    index y ox oy (add p q) = index y ox oy p + coord y q := by
  cases y <;> simp [index, coord, add] <;> omega

def rowLevel (y neg : Bool) (ox oy : Nat) (r : Int) : Int :=
  let k := r - (if y then (oy : Int) else (ox : Int))
  if neg then -k else k

theorem row_level (y neg : Bool) (ox oy : Nat) (p : Cell) :
    rowLevel y neg ox oy (index y ox oy p) = level y neg p := by
  cases y <;> cases neg <;> simp [rowLevel, index, level, coord]

/-- Check a single source row, unless the threshold excludes it. -/
def atRow (a : Pair) (i : Bool) (ox oy w before after : Nat) (r : Int) : Bool :=
  if (side a i).cut ≤ rowLevel a.yAxis (side a i).negative ox oy r then
    sameRow (rowAt w before r)
      (rowAt w after (r + coord a.yAxis (side a i).drift))
      (coord (!a.yAxis) (side a i).drift)
  else true

def checkPlane (a : Pair) (i : Bool) (ox oy w h before after : Nat) : Bool :=
  (List.range (h+4)).all fun k => atRow a i ox oy w before after ((k : Int)-2)

/-- h is a common upper bound on the number of rows in either bitmap. -/
def checkBoards (a : Pair) (ox oy w h before after : Nat) : Bool :=
  (before >>> (h*w) == 0) && (after >>> (h*w) == 0) &&
  checkPlane a false ox oy w h before after &&
  checkPlane a true ox oy w h before after

theorem rowBound {a : Pair} (ha : Valid a) (i : Bool) :
    -2 ≤ coord a.yAxis (side a i).drift ∧ coord a.yAxis (side a i).drift ≤ 2 := by
  have lev : level a.yAxis (side a i).negative (side a i).drift = 2 := by
    cases i
    · exact ha.2.1
    · exact ha.2.2.1
  unfold level at lev
  split at lev <;> omega

theorem atRow_all {a : Pair} {i : Bool} {ox oy w h before after : Nat}
    (ha : Valid a) (hb : before >>> (h*w) = 0) (hc : after >>> (h*w) = 0)
    (plane : checkPlane a i ox oy w h before after = true) (r : Int) :
    atRow a i ox oy w before after r = true := by
  have bound := rowBound ha i
  by_cases hl : r < -2
  · have zero1 : rowAt w before r = 0 := below _ _ (by omega)
    have zero2 : rowAt w after (r + coord a.yAxis (side a i).drift) = 0 :=
      below _ _ (by omega)
    simp [atRow, zero1, zero2, sameRow]
  by_cases hu : (h : Int)+2 ≤ r
  · have zero1 : rowAt w before r = 0 := above hb (by omega)
    have zero2 : rowAt w after (r + coord a.yAxis (side a i).drift) = 0 :=
      above hc (by omega)
    simp [atRow, zero1, zero2, sameRow]
  unfold checkPlane at plane
  have ok := List.all_eq_true.mp plane (r+2).toNat (List.mem_range.mpr (by omega))
  rwa [show ((r+2).toNat : Int)-2 = r by omega] at ok

theorem boards_spec {a : Pair} {ox oy w h before after : Nat}
    (ha : Valid a) (check : checkBoards a ox oy w h before after = true)
    (i : Bool) (p : Cell) (hp : inside a i p = true) :
    pixel a.yAxis ox oy w after (add p (side a i).drift) =
    pixel a.yAxis ox oy w before p := by
  simp only [checkBoards, Bool.and_eq_true, Nat.beq_eq_true_eq] at check
  obtain ⟨⟨⟨hb,hc⟩,h0⟩,h1⟩ := check
  have plane : checkPlane a i ox oy w h before after = true := by
    cases i
    · exact h0
    · exact h1
  have ar := atRow_all ha hb hc plane (index a.yAxis ox oy p)
  have inZone : (side a i).cut ≤ level a.yAxis (side a i).negative p :=
    of_decide_eq_true hp
  rw [atRow, row_level, if_pos inZone] at ar
  rw [pixel_row, pixel_row, index_add, index_add (!a.yAxis)]
  exact sameRow_spec ar _

end TwoFront.Axis

namespace PackedAnt
structure Trace where
  board : Nat
  p : Nat
  q : Nat
  d : Nat
  e : Nat
  bad : Nat

def guard (w u p : Nat) : Nat :=
  Nat.add (Nat.sub u p) (Nat.sub 1 (Nat.mod p w))

def tick (w u step flip : Nat) (s : Trace) : Trace :=
  let p := s.p
  let q := s.q
  let b := s.board
  let d := Nat.xor flip (Nat.xor s.d (Nat.land (Nat.shiftRight b p) 1))
  let e := Nat.xor flip (Nat.xor s.e (Nat.land (Nat.shiftRight b q) 1))
  let f := Nat.add step step
  ⟨Nat.xor b (Nat.xor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)),
   Nat.sub (Nat.add p step) (Nat.mul d f), Nat.sub (Nat.add q step) (Nat.mul e f),
   d, e, Nat.add s.bad (Nat.add (guard w u p) (guard w u q))⟩

end PackedAnt

namespace PackedAnt

noncomputable def shadeAt (f : Nat → TwoFront.Cell) (B : Nat) : TwoFront.Color := by
  classical
  exact fun z => if h : ∃ i, f i = z then B.testBit (Classical.choose h) else false

theorem shade_read {f : Nat → TwoFront.Cell} (hf : ∀ i j, f i = f j ↔ i = j)
    (B i : Nat) : shadeAt f B (f i) = B.testBit i := by
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  unfold shadeAt
  rw [dif_pos h, (hf _ _).mp (Classical.choose_spec h)]

theorem shade_empty (f : Nat → TwoFront.Cell) : shadeAt f 0 = fun _ => false := by
  funext z
  unfold shadeAt
  split <;> simp

theorem shade_tick {f : Nat → TwoFront.Cell} (hf : ∀ i j, f i = f j ↔ i = j)
    (B p q : Nat) :
    shadeAt f (Nat.xor B (Nat.xor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) =
      TwoFront.flip (TwoFront.flip (shadeAt f B) (f p)) (f q) := by
  funext z
  by_cases h : ∃ i, f i = z
  · obtain ⟨i, rfl⟩ := h
    change shadeAt f (B ^^^ ((1 <<< p) ^^^ (1 <<< q))) (f i) = _
    simp only [TwoFront.flip, shade_read hf, hf, Nat.testBit_xor, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    by_cases hp : p = i <;> by_cases hq : q = i <;>
      simp [hp, hq, eq_comm (a := i)]
  · have hp : z ≠ f p := fun e => h ⟨p, e.symm⟩
    have hq : z ≠ f q := fun e => h ⟨q, e.symm⟩
    simp [TwoFront.flip, hp, hq, shadeAt, h]

theorem getbit (B p : Nat) : Nat.land (Nat.shiftRight B p) 1 = (B.testBit p).toNat := by
  change (B >>> p) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

end PackedAnt

namespace PackedAnt
open TwoFront

def pos (w u k p : Nat) : TwoFront.Cell :=
  ((p:Int) - ((p/w:Nat):Int)*u - ((k:Int) - ((k/w:Nat):Int)*u),
   ((p/w:Nat):Int) - ((k/w:Nat):Int))

theorem pos_inj (w u k p q : Nat) : pos w u k p = pos w u k q ↔ p = q := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [pos] at h₁ h₂
    have hd : p/w = q/w := by omega
    rw [hd] at h₁
    omega
  · rintro rfl
    rfl

private theorem row_delta {w p q : Nat} (hw : 1 < w)
    (hp : 0 < p%w) (hq : 0 < q%w) (m : Nat)
    (lo : p + w*m ≤ q+1) (hi : q ≤ p + w*m + 1) :
    q/w = p/w + m := by
  have pp := Nat.mod_add_div p w
  have qq := Nat.mod_add_div q w
  have lp := Nat.mod_lt p (by omega : 0 < w)
  have lq := Nat.mod_lt q (by omega : 0 < w)
  by_cases e : q/w < p/w + m
  · have h := Nat.mul_le_mul_left w (show q/w + 1 ≤ p/w + m from e)
    rw [Nat.mul_succ, Nat.mul_add] at h
    omega
  by_cases e' : p/w + m < q/w
  · have h := Nat.mul_le_mul_left w (show p/w + m + 1 ≤ q/w from e')
    rw [Nat.mul_succ, Nat.mul_add] at h
    omega
  omega

theorem pos_right {w u k p q : Nat} (hw : 1 < w) (hu : w ≤ u+1) (hv : u ≤ w+1)
    (hp : 0 < p%w) (hq : 0 < q%w) (he : q = p+1) :
    pos w u k q = TwoFront.add (pos w u k p) (1,0) := by
  -- Keep the same stride hypotheses as pos_up for both move directions.
  have _bounds := And.intro hu hv
  have hd : q/w = p/w := row_delta hw hp hq 0 (by omega) (by omega)
  simp only [pos, TwoFront.add, hd, Prod.mk.injEq]
  constructor <;> omega

theorem pos_up {w u k p q : Nat} (hw : 1 < w) (hu : w ≤ u+1) (hv : u ≤ w+1)
    (hp : 0 < p%w) (hq : 0 < q%w) (he : q = p+u) :
    pos w u k q = TwoFront.add (pos w u k p) (0,1) := by
  have hd : q/w = p/w + 1 := row_delta hw hp hq 1 (by omega) (by omega)
  simp only [pos, TwoFront.add, hd, Prod.mk.injEq, Int.natCast_add,
    Int.natCast_one, Int.add_mul, Int.one_mul]
  constructor <;> omega

end PackedAnt

namespace PackedAnt
open TwoFront
structure Width (w u : Nat) : Prop where
  hw : 1 < w
  hu : w ≤ u+1
  hv : u ≤ w+1

def heading (h : Bool) (d : Nat) : Cell :=
  if h then (if d = 0 then 1 else -1, 0) else (0, if d = 0 then 1 else -1)

def Good (w : Nat) (s : Trace) : Prop := s.bad = 0 ∧ 0 < s.p%w ∧ 0 < s.q%w
def Small (s : Trace) : Prop := s.d < 2 ∧ s.e < 2

theorem guard_eq (w u p : Nat) : guard w u p = 0 ↔ u ≤ p ∧ 0 < p%w := by
  change (u-p)+(1-p%w) = 0 ↔ _
  omega

def turn (h : Bool) (d B p : Nat) : Nat :=
  Nat.xor h.toNat (Nat.xor d (Nat.land (Nat.shiftRight B p) 1))

def hop (r p s : Nat) : Nat := Nat.sub (Nat.add p r) (Nat.mul s (Nat.add r r))

end PackedAnt

namespace MovingAnt
open TwoFront TwoFront.Axis

def front (d c z : Cell) : Prop := d.1*c.1 ≤ d.1*z.1 ∧ d.2*c.2 ≤ d.2*z.2
instance (d c z : Cell) : Decidable (front d c z) := by unfold front; infer_instance

def geometry (a b p q : Cell) : Prop :=
  p.1.natAbs ≤ 1215 ∧ p.2.natAbs ≤ 1215 ∧ q.1.natAbs ≤ 1215 ∧ q.2.natAbs ≤ 1215 ∧
  a.1.natAbs = 2 ∧ a.2.natAbs = 2 ∧ b.1.natAbs = 2 ∧ b.2.natAbs = 2 ∧
  (a = b ∨ (a.1 = -b.1 ∧ a.1*q.1 < a.1*p.1) ∨ (a.2 = -b.2 ∧ a.2*q.2 < a.2*p.2))
instance (a b p q : Cell) : Decidable (geometry a b p q) := by unfold geometry; infer_instance

def Goal (x y : Int) : Prop :=
  ∃ N : Nat, N ≤ 72904 ∧ ∃ a b p q : Cell,
    let s := run (initial (0,0) (x,y)) N
    let t := run s 104
    geometry a b p q ∧
    (∀ i : Nat, i < 104 →
      front a p ((run s i).ant false).pos ∧ front b q ((run s i).ant true).pos) ∧
    t.ant false = shift (s.ant false) a ∧ t.ant true = shift (s.ant true) b ∧
    (∀ z, front a p z → t.board (add z a) = s.board z) ∧
    (∀ z, front b q z → t.board (add z b) = s.board z)

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

def place (y : Bool) (w u k p : Nat) : Cell :=
  if y then pos w u k p else ((pos w u k p).2, (pos w u k p).1)

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

/- The first coordinate in the transformed plane is the row, whichever
axis the cut used originally. Keeping this coordinate unchanged allows
the existing half-plane checker to handle both orientations. -/
private def shear (y : Bool) (w u : Nat) (p : Cell) : Cell :=
  (coord y p, coord (!y) p + coord y p * ((u : Int) - (w : Int)))

private theorem shear_add (y : Bool) (w u : Nat) (p q : Cell) :
    shear y w u (add p q) = add (shear y w u p) (shear y w u q) := by
  apply Prod.ext
  · exact coord_add y p q
  · change coord (!y) (add p q) + coord y (add p q) * ((u : Int) - (w : Int)) =
      (coord (!y) p + coord y p * ((u : Int) - (w : Int))) +
      (coord (!y) q + coord y q * ((u : Int) - (w : Int)))
    rw [coord_add, coord_add, Int.add_mul]
    omega

private def grid (y : Bool) (w u k : Nat) (p : Cell) : Cell :=
  add (shear y w u p) (((k/w : Nat) : Int), ((k%w : Nat) : Int))

private theorem grid_inj (y : Bool) (w u k : Nat) {p q : Cell}
    (h : grid y w u k p = grid y w u k q) : p = q := by
  have e := (TwoFront.add_cancel _ _ _).mp h
  have r : coord y p = coord y q := congrArg Prod.fst e
  have c := congrArg Prod.snd e
  simp only [shear, r] at c
  have d : coord (!y) p = coord (!y) q := by omega
  cases y
  · exact Prod.ext r d
  · exact Prod.ext d r

private theorem grid_place (y : Bool) (w u k j : Nat) :
    grid y w u k (place y w u k j) =
      (((j/w : Nat) : Int), ((j%w : Nat) : Int)) := by
  have r : coord y (place y w u k j) = ((j/w : Nat) : Int) - ((k/w : Nat) : Int) := by
    cases y <;> rfl
  have c : coord (!y) (place y w u k j) =
      (j : Int) - ((j/w : Nat) : Int)*u - ((k : Int) - ((k/w : Nat) : Int)*u) := by
    cases y <;> rfl
  have decomp (n : Nat) : ((n/w : Nat) : Int)*w + ((n%w : Nat) : Int) = (n : Int) := by
    simpa only [Int.natCast_add, Int.natCast_mul] using
      congrArg (fun t : Nat => (t : Int)) (Nat.div_add_mod' n w)
  have dj := decomp j
  have dk := decomp k
  apply Prod.ext <;> simp only [grid, add, shear, r, c, Int.sub_mul, Int.mul_sub] <;> omega

theorem place_unique (y : Bool) (w u k i j : Nat) :
    place y w u k i = place y w u k j ↔ i = j := by
  constructor
  · intro e
    apply (pos_inj w u k i j).mp
    cases y
    · exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · exact e
  · rintro rfl
    rfl

/-- The bitmap is white outside the half-strip of valid addresses.
In particular, pixels that would wrap to the next row stay white. -/
private theorem shade_pixel {w : Nat} (hw : 1 < w) (y : Bool) (u k B : Nat) (p : Cell) :
    shadeAt (place y w u k) B p =
      pixel false (k/w) (k%w) w B (shear y w u p) := by
  let g := grid y w u k p
  change shadeAt (place y w u k) B p =
    if 0 ≤ g.1 ∧ 0 ≤ g.2 ∧ g.2 < (w : Int)
    then B.testBit (g.1.toNat * w + g.2.toNat) else false
  split
  · rename_i valid
    let j := g.1.toNat * w + g.2.toNat
    have hc : g.2.toNat < w := by omega
    have hr : j/w = g.1.toNat := by
      unfold j
      rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hc,
        Nat.add_zero]
    have hm : j%w = g.2.toNat := Nat.mul_add_mod_of_lt hc
    have eq : place y w u k j = p := by
      apply grid_inj y w u k
      rw [grid_place, hr, hm]
      exact Prod.ext (show (g.1.toNat : Int) = g.1 by omega)
        (show (g.2.toNat : Int) = g.2 by omega)
    exact (congrArg (shadeAt (place y w u k) B) eq.symm).trans
      (shade_read (place_unique y w u k) B j)
  · rename_i outside
    have no : ¬ ∃ j, place y w u k j = p := by
      rintro ⟨j, hj⟩
      have e : g = (((j/w : Nat) : Int), ((j%w : Nat) : Int)) :=
        (congrArg (grid y w u k) hj.symm).trans (grid_place y w u k j)
      rw [e] at outside
      have h := Nat.mod_lt j (by omega : 0 < w)
      change ¬ (0 ≤ ((j/w : Nat) : Int) ∧ 0 ≤ ((j%w : Nat) : Int) ∧
        ((j%w : Nat) : Int) < (w : Int)) at outside
      exact outside ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.ofNat_lt.mpr h⟩
    unfold shadeAt
    rw [dif_neg no]

private def shearPair (a : Pair) (w u : Nat) : Pair :=
  ⟨false, {a.left with drift := shear a.yAxis w u a.left.drift},
    {a.right with drift := shear a.yAxis w u a.right.drift}⟩

private theorem shear_valid {a : Pair} (ha : Valid a) (w u : Nat) :
    Valid (shearPair a w u) := by
  refine ⟨?_, ha.2.1, ha.2.2.1, ?_⟩
  · change coord a.yAxis a.left.drift ≠ 0
    have h := ha.2.1
    unfold level at h
    split at h <;> omega
  · rcases ha.2.2.2 with h|h
    · exact Or.inl ⟨congrArg (shear a.yAxis w u) h.1, h.2⟩
    · exact Or.inr h

def boards (a : Pair) (w u k h before after : Nat) : Bool :=
  checkBoards (shearPair a w u) (k/w) (k%w) w h before after

theorem boards_spec {a : Pair} {w u k h before after : Nat}
    (hw : 1 < w) (ha : Valid a) (check : boards a w u k h before after = true)
    (i : Bool) (p : Cell) (hp : inside a i p = true) :
    shadeAt (place a.yAxis w u k) after (add p (side a i).drift) =
      shadeAt (place a.yAxis w u k) before p := by
  have zone : inside (shearPair a w u) i (shear a.yAxis w u p) = true := by
    cases i <;> exact hp
  have drift : (side (shearPair a w u) i).drift = shear a.yAxis w u (side a i).drift := by
    cases i <;> rfl
  unfold boards at check
  have ok := TwoFront.Axis.boards_spec (shear_valid ha w u) check i _ zone
  rw [drift] at ok
  rw [shade_pixel hw, shade_pixel hw, shear_add]
  exact ok

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

def stride (y h : Bool) (u : Nat) := if h == y then u else 1
def move (y : Bool) (w u : Nat) (h : Bool) (s : Trace) := tick w u (stride y h u) h.toNat s

def powerY : Nat → Bool → Nat → Nat → Trace → Trace
  | 0, y, w, u, s => move y w u true (move y w u false s)
  | k+1, y, w, u, s => powerY k y w u (powerY k y w u s)

def manyY : Nat → Nat → Bool → Nat → Nat → Trace → Trace
  | 0, _, _, _, _, s => s
  | k+1, n, y, w, u, s =>
    if n < 2^k then manyY k n y w u s else manyY k (n-2^k) y w u (powerY k y w u s)

noncomputable def readT (y : Bool) (w u k : Nat) (h : Bool) (s : Trace) : State :=
  ⟨shadeAt (place y w u k) s.board, fun i =>
    if i then ⟨place y w u k s.q, heading h s.e⟩ else ⟨place y w u k s.p, heading h s.d⟩⟩

theorem headY (y : Bool) {w u k d p q B : Nat} (h : Bool) (W : Width w u)
    (sd : d < 2) (hp : u ≤ p) (hp' : 0 < p % w) (hq : 0 < q % w)
    (e : q = hop (stride y h u) p (turn h d B p)) :
    turn h d B p < 2 ∧
    (⟨place y w u k q, heading (!h) (turn h d B p)⟩ : Head) =
      advance (shadeAt (place y w u k) B) ⟨place y w u k p, heading h d⟩ := by
  have h1 : 0 < u := by have := W.hw; have := W.hu; omega
  have v := shade_read (place_unique y w u k) B p
  unfold advance
  simp only [turn, getbit, v]
  simp only [hop,turn,getbit,Nat.sub_eq,Nat.add_eq,Nat.mul_eq] at e
  have he : d=0 ∨ d=1 := by omega
  have left (a : q+1=p) : place y w u k q =
      TwoFront.add (place y w u k p) (if y then (-1,0) else (0,-1)) := by
    have b := pos_right (k := k) W.hw W.hu W.hv hq hp' a.symm
    cases y <;> apply Prod.ext <;> simp [place,b,TwoFront.add] <;> omega
  have down (a : q+u=p) : place y w u k q =
      TwoFront.add (place y w u k p) (if y then (0,-1) else (-1,0)) := by
    have b := pos_up (k := k) W.hw W.hu W.hv hq hp' a.symm
    cases y <;> apply Prod.ext <;> simp [place,b,TwoFront.add] <;> omega
  have right (a : q=p+1) : place y w u k q =
      TwoFront.add (place y w u k p) (if y then (1,0) else (0,1)) := by
    have b := pos_right (k := k) W.hw W.hu W.hv hp' hq a
    cases y <;> apply Prod.ext <;> simp [place,b,TwoFront.add] <;> omega
  have up (a : q=p+u) : place y w u k q =
      TwoFront.add (place y w u k p) (if y then (0,1) else (1,0)) := by
    have b := pos_up (k := k) W.hw W.hu W.hv hp' hq a
    cases y <;> apply Prod.ext <;> simp [place,b,TwoFront.add] <;> omega
  rcases he with rfl|rfl <;> cases y <;> cases h <;> cases ec : B.testBit p <;>
    simp [ec,heading,Bool.toNat,Nat.xor_eq,stride] at e ⊢
  all_goals first
    | exact right (by omega)
    | exact up (by omega)
    | exact left (by omega)
    | exact down (by omega)

theorem back {y : Bool} {w u : Nat} {h : Bool} {s : Trace} (hgood : Good w (move y w u h s)) :
    Good w s ∧ u ≤ s.p ∧ u ≤ s.q := by
  have he : Nat.add s.bad (Nat.add (guard w u s.p) (guard w u s.q)) = 0 := hgood.1
  simp only [Nat.add_eq, Nat.add_eq_zero_iff, guard_eq] at he
  exact ⟨⟨he.1,he.2.1.2,he.2.2.2⟩,he.2.1.1,he.2.2.1⟩

theorem oneY {y : Bool} {w u : Nat} (k : Nat) (h : Bool) (s : Trace)
    (W : Width w u) (sd : Small s) (hg : Good w (move y w u h s)) :
    Small (move y w u h s) ∧ readT y w u k (!h) (move y w u h s) =
      TwoFront.step (readT y w u k h s) := by
  obtain ⟨old,up,uq⟩ := back hg
  have l := headY y (k:=k) (B:=s.board) h W sd.1 up old.2.1 hg.2.1 rfl
  have r := headY y (k:=k) (B:=s.board) h W sd.2 uq old.2.2 hg.2.2 rfl
  exact ⟨⟨l.1,r.1⟩,(same_state _ _).mpr ⟨shade_tick (place_unique y w u k) s.board s.p s.q,l.2,r.2⟩⟩

def Chain (y : Bool) (w u k n : Nat) (a b : Trace) : Prop :=
  Good w b → Good w a ∧ (Small a → Small b ∧
    readT y w u k false b = run (readT y w u k false a) n)

theorem composeY {y : Bool} {w u k n m t : Nat} {a b c : Trace}
    (x : Chain y w u k n a b) (next : Chain y w u k m b c) (h : t = n + m) :
    Chain y w u k t a c := by
  intro hc
  obtain ⟨hb,fb⟩ := next hc
  obtain ⟨ha,fa⟩ := x hb
  refine ⟨ha,fun sa => ?_⟩
  obtain ⟨sb,eb⟩ := fa sa
  obtain ⟨sc,ec⟩ := fb sb
  rw [h,run_add,← eb]
  exact ⟨sc,ec⟩

theorem powY {y : Bool} {w u : Nat} (k t : Nat) (W : Width w u) (s : Trace) :
    Chain y w u k (2 * 2^t) s (powerY t y w u s) := by
  induction t generalizing s with
  | zero =>
    change Chain y w u k 2 s (move y w u true (move y w u false s))
    intro hg
    have ep := (back hg).1
    refine ⟨(back ep).1,fun hs => ?_⟩
    obtain ⟨h1,e1⟩ := oneY k false s W hs ep
    obtain ⟨h2,e2⟩ := oneY k true _ W h1 hg
    change readT y w u k true _ = _ at e1
    rw [e1] at e2
    exact ⟨h2,e2⟩
  | succ t ih =>
    rw [powerY]
    exact composeY (ih _) (ih _) (by rw [Nat.pow_succ]; omega)

theorem specY {y : Bool} {w u : Nat} (k t n : Nat) (W : Width w u) (s : Trace)
    (hn : n < 2^t) : Chain y w u k (2*n) s (manyY t n y w u s) := by
  induction t generalizing n s with
  | zero =>
    rw [Nat.pow_zero] at hn
    have : n=0 := by omega
    subst n
    exact fun h => ⟨h,fun a => ⟨a,rfl⟩⟩
  | succ t ih =>
    rw [manyY]
    split
    · exact ih _ _ (by assumption)
    · rw [Nat.pow_succ] at hn
      exact composeY (powY k t W s) (ih _ _ (by omega)) (by omega)

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

def inBoth (a : Pair) (p q r t : Cell) : Prop :=
  front a.left.drift p r ∧ front a.right.drift q t
instance (a : Pair) (p q r t : Cell) : Decidable (inBoth a p q r t) := by
  unfold inBoth
  infer_instance

def watch (a : Pair) (p q : Cell) (w u k : Nat) (s : Trace) : Bool :=
  decide (inBoth a p q (place a.yAxis w u k s.p) (place a.yAxis w u k s.q))

def sweep (a : Pair) (p q : Cell) (w u k : Nat) : Nat → Bool → Trace → Trace × Bool
  | 0, _, s => (s,true)
  | n+1, h, s =>
    let r := sweep a p q w u k n (!h) (move a.yAxis w u h s)
    (r.1, watch a p q w u k s && r.2)

def safe (w : Nat) (s : Trace) := decide (s.bad = 0 ∧ 0 < s.p%w ∧ 0 < s.q%w)

def moved (a : Pair) (w u k : Nat) (s t : Trace) : Bool :=
  decide (t.d = s.d ∧ t.e = s.e ∧
    place a.yAxis w u k t.p = add (place a.yAxis w u k s.p) a.left.drift ∧
    place a.yAxis w u k t.q = add (place a.yAxis w u k s.q) a.right.drift)

def trial (a : Pair) (p q : Cell) (n w u k l H : Nat) : Bool :=
  let s := manyY 16 n a.yAxis w u ⟨0,k,l,0,0,0⟩
  let z := sweep a p q w u k 104 false s
  safe w z.1 && z.2 && moved a w u k s z.1 && boards a w u k H s.board z.1.board

def limitOK (a : Pair) (p q : Cell) (x y : Int) (n w u k l : Nat) : Bool :=
  decide (2*n ≤ 72904 ∧ 1 < w ∧ w ≤ u+1 ∧ u ≤ w+1 ∧ place a.yAxis w u k l = (x,y) ∧
    geometry a.left.drift a.right.drift p q ∧ Valid a ∧
    level a.yAxis a.left.negative p = a.left.cut ∧ level a.yAxis a.right.negative q = a.right.cut)

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

def finalAxis : Nat → Bool → Bool
  | 0, h => h
  | n+1, h => finalAxis n (!h)

theorem sweep_spec (a : Pair) (p q : Cell) {w u : Nat} (k : Nat) (W : Width w u)
    (n : Nat) (h : Bool) (s : Trace) :
    let z := sweep a p q w u k n h s
    let start := readT a.yAxis w u k h s
    Good w z.1 → Good w s ∧
    (Small s → z.2 = true →
      readT a.yAxis w u k (finalAxis n h) z.1 = run start n ∧
      ∀ i : Nat, i < n → inBoth a p q ((run start i).ant false).pos ((run start i).ant true).pos) := by
  induction n generalizing h s with
  | zero =>
    exact fun hg => ⟨hg,fun _ _ => ⟨rfl, fun i hi => by omega⟩⟩
  | succ n ih =>
    intro z start hg
    let v := move a.yAxis w u h s
    obtain ⟨hv,hf⟩ := ih (!h) v hg
    refine ⟨(back hv).1,fun hs hz => ?_⟩
    change (watch a p q w u k s && (sweep a p q w u k n (!h) v).2) = true at hz
    simp only [Bool.and_eq_true] at hz
    obtain ⟨first,rest⟩ := hz
    obtain ⟨small,step_eq⟩ := oneY k h s W hs hv
    obtain ⟨last,path⟩ := hf small rest
    have shiftRun (i : Nat) : run start (i+1) = run (readT a.yAxis w u k (!h) v) i := by
      rw [Nat.add_comm, run_add]
      exact congrArg (fun e => run e i) step_eq.symm
    constructor
    · rw [shiftRun]
      exact last
    · intro i hi
      cases i with
      | zero => exact of_decide_eq_true first
      | succ i =>
        rw [shiftRun]
        exact path i (by omega)

theorem within (a : Pair) (i : Bool) (p z : Cell)
    (rise : level a.yAxis (side a i).negative (side a i).drift = 2)
    (cut : level a.yAxis (side a i).negative p = (side a i).cut)
    (hz : front (side a i).drift p z) : inside a i z = true := by
  have h : coord a.yAxis (side a i).drift * coord a.yAxis p ≤
      coord a.yAxis (side a i).drift * coord a.yAxis z := by
    cases e : a.yAxis
    · exact hz.1
    · exact hz.2
  apply decide_eq_true
  rw [← cut]
  unfold level at rise ⊢
  split at rise <;> rename_i hx
  · rw [if_pos hx, if_pos hx]
    rw [show coord a.yAxis (side a i).drift = -2 by omega] at h
    omega
  · rw [if_neg hx, if_neg hx]
    rw [rise] at h
    omega

theorem valid (a : Pair) (p q : Cell) (x y : Int) (n w u k l H : Nat)
    (ok : limitOK a p q x y n w u k l = true)
    (test : trial a p q n w u k l H = true) : Goal x y := by
  unfold limitOK at ok
  obtain ⟨hn,hw,hu,hv,placeQ,geom,ha,cp,cq⟩ := of_decide_eq_true ok
  have W : Width w u := ⟨hw,hu,hv⟩
  let i : Trace := ⟨0,k,l,0,0,0⟩
  let s := manyY 16 n a.yAxis w u i
  let z := sweep a p q w u k 104 false s
  let t := z.1
  change (safe w t && z.2 && moved a w u k s t && boards a w u k H s.board t.board) = true at test
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨⟨safeT,hz⟩,heads⟩,colors⟩ := test
  have hg : Good w t := by unfold Good; exact of_decide_eq_true safeT
  obtain ⟨hs,go⟩ := sweep_spec a p q k W 104 false s hg
  have hi : readT a.yAxis w u k false i = initial (0,0) (x,y) := by
    refine (same_state _ _).mpr ⟨shade_empty _,?_,?_⟩
    · simp [readT,i,initial,place,pos,heading]
    · simp [readT,i,initial,heading,placeQ]
  have chain := specY (y:=a.yAxis) k 16 n W i (by omega)
  have sm : Small i := ⟨show 0 < 2 by decide,show 0 < 2 by decide⟩
  obtain ⟨small,es⟩ := (chain hs).2 sm
  obtain ⟨et,path⟩ := go small hz
  change readT a.yAxis w u k false t = _ at et
  unfold moved at heads
  obtain ⟨hd,he,hp,hq⟩ := of_decide_eq_true heads
  refine ⟨2*n,hn,a.left.drift,a.right.drift,p,q,?_⟩
  change readT a.yAxis w u k false s = _ at es
  dsimp only
  rw [← hi,← es,← et]
  refine ⟨geom,path,?_,?_,?_,?_⟩
  · simp [readT,shift,hp,hd]
  · simp [readT,shift,hq,he]
  · intro v hf
    exact MovingAnt.boards_spec hw ha colors false v (within a false p v ha.2.1 cp hf)
  · intro v hf
    exact MovingAnt.boards_spec hw ha colors true v (within a true q v ha.2.2.1 cq hf)

end MovingAnt

namespace MovingAnt
open TwoFront TwoFront.Axis PackedAnt

def sameTrace (s t : Trace) : Bool :=
  (s.board == t.board) && (s.p == t.p) && (s.q == t.q) &&
  (s.d == t.d) && (s.e == t.e) && (s.bad == t.bad)

theorem trace_eq {s t : Trace} (h : sameTrace s t = true) : s = t := by
  simp only [sameTrace,Bool.and_eq_true,Nat.beq_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb,hp⟩,hq⟩,hd⟩,he⟩,hf⟩ := h
  cases s; cases t
  simp only at hb hp hq hd he hf
  rw [hb,hp,hq,hd,he,hf]

theorem segment (y : Bool) (w u k n : Nat) (a b : Trace)
    (bound : decide (1 < w ∧ w ≤ u+1 ∧ u ≤ w+1 ∧ n < 2^16) = true)
    (h : sameTrace (manyY 16 n y w u a) b = true) :
    Chain y w u k (2*n) a b := by
  obtain ⟨hw,hu,hv,hn⟩ := of_decide_eq_true bound
  rw [← trace_eq h]
  exact specY k 16 n ⟨hw,hu,hv⟩ a hn

def post (a : Pair) (p q : Cell) (n w u k H : Nat) (snap : Trace) : Bool :=
  let s := manyY 16 n a.yAxis w u snap
  let z := sweep a p q w u k 104 false s
  safe w z.1 && z.2 && moved a w u k s z.1 && boards a w u k H s.board z.1.board

theorem complete (a : Pair) (p q : Cell) (x y : Int) (start rest w u k l H : Nat) (snap : Trace)
    (ok : limitOK a p q x y (start+rest) w u k l = true)
    (hist : Chain a.yAxis w u k (2*start) ⟨0,k,l,0,0,0⟩ snap)
    (test : post a p q rest w u k H snap = true) : Goal x y := by
  unfold limitOK at ok
  obtain ⟨hn,hw,hu,hv,placeQ,geom,ha,cp,cq⟩ := of_decide_eq_true ok
  have W : Width w u := ⟨hw,hu,hv⟩
  let i : Trace := ⟨0,k,l,0,0,0⟩
  let s := manyY 16 rest a.yAxis w u snap
  let z := sweep a p q w u k 104 false s
  let t := z.1
  change (safe w t && z.2 && moved a w u k s t && boards a w u k H s.board t.board) = true at test
  simp only [Bool.and_eq_true] at test
  obtain ⟨⟨⟨safeT,hz⟩,heads⟩,colors⟩ := test
  have hg : Good w t := by unfold Good; exact of_decide_eq_true safeT
  obtain ⟨hs,go⟩ := sweep_spec a p q k W 104 false s hg
  have hi : readT a.yAxis w u k false i = initial (0,0) (x,y) := by
    refine (same_state _ _).mpr ⟨shade_empty _,?_,?_⟩
    · simp [readT,i,initial,place,pos,heading]
    · simp [readT,i,initial,heading,placeQ]
  have chain : Chain a.yAxis w u k (2*(start+rest)) i s :=
    composeY hist (specY k 16 rest W snap (by omega)) (by omega)
  have sm : Small i := ⟨show 0 < 2 by decide,show 0 < 2 by decide⟩
  obtain ⟨small,es⟩ := (chain hs).2 sm
  obtain ⟨et,path⟩ := go small hz
  change readT a.yAxis w u k false t = _ at et
  unfold moved at heads
  obtain ⟨hd,he,hp,hq⟩ := of_decide_eq_true heads
  refine ⟨2*(start+rest),hn,a.left.drift,a.right.drift,p,q,?_⟩
  change readT a.yAxis w u k false s = _ at es
  dsimp only
  rw [← hi,← es,← et]
  refine ⟨geom,path,?_,?_,?_,?_⟩
  · simp [readT,shift,hp,hd]
  · simp [readT,shift,hq,he]
  · intro v hf
    exact MovingAnt.boards_spec hw ha colors false v (within a false p v ha.2.1 cp hf)
  · intro v hf
    exact MovingAnt.boards_spec hw ha colors true v (within a true q v ha.2.2.1 cq hf)

end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t0 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 93 93 2765 2814 62 = true := by decide +kernel
theorem h0 : Goal 1 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (-44) 5196 93 93 2765 2814 62 (by decide +kernel) t0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t1 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 91 91 2705 2754 62 = true := by decide +kernel
theorem h1 : Goal 1 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (-42) 5196 91 91 2705 2754 62 (by decide +kernel) t1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t2 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 89 89 2645 2694 62 = true := by decide +kernel
theorem h2 : Goal 1 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (-40) 5196 89 89 2645 2694 62 (by decide +kernel) t2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t3 : trial ⟨false,⟨false, 114, (2,2)⟩,⟨true, 17, (-2,2)⟩⟩ (114,-1215) (-17,-1215) 6472 127 127 3354 3453 148 = true := by decide +kernel
theorem h3 : Goal 1 (-28) := valid ⟨false,⟨false, 114, (2,2)⟩,⟨true, 17, (-2,2)⟩⟩ (114,-1215) (-17,-1215) 1 (-28) 6472 127 127 3354 3453 148 (by decide +kernel) t3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t4 : trial ⟨true,⟨false, 146, (-2,2)⟩,⟨true, 20, (2,-2)⟩⟩ (1215,146) (-1215,-20) 10456 109 110 2975 4956 182 = true := by decide +kernel
theorem h4 : Goal 1 (18) := valid ⟨true,⟨false, 146, (-2,2)⟩,⟨true, 20, (2,-2)⟩⟩ (1215,146) (-1215,-20) 1 (18) 10456 109 110 2975 4956 182 (by decide +kernel) t4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t5 : trial ⟨false,⟨true, 10, (-2,2)⟩,⟨false, 267, (2,-2)⟩⟩ (-10,-1215) (267,1215) 8940 93 94 1871 1985 298 = true := by decide +kernel
theorem h5 : Goal 1 (20) := valid ⟨false,⟨true, 10, (-2,2)⟩,⟨false, 267, (2,-2)⟩⟩ (-10,-1215) (267,1215) 1 (20) 8940 93 94 1871 1985 298 (by decide +kernel) t5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t6 : trial ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 6532 118 117 5259 9004 101 = true := by decide +kernel
theorem h6 : Goal 1 (32) := valid ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 1 (32) 6532 118 117 5259 9004 101 (by decide +kernel) t6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t7 : trial ⟨false,⟨true, 86, (-2,-2)⟩,⟨false, 31, (2,2)⟩⟩ (-86,1215) (31,-1215) 7796 124 123 11830 11987 134 = true := by decide +kernel
theorem h7 : Goal 1 (34) := valid ⟨false,⟨true, 86, (-2,-2)⟩,⟨false, 31, (2,2)⟩⟩ (-86,1215) (31,-1215) 1 (34) 7796 124 123 11830 11987 134 (by decide +kernel) t7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t8 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 87 87 2547 2672 62 = true := by decide +kernel
theorem h8 : Goal 1 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (38) 5196 87 87 2547 2672 62 (by decide +kernel) t8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t9 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 89 89 2605 2734 62 = true := by decide +kernel
theorem h9 : Goal 1 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (40) 5196 89 89 2605 2734 62 (by decide +kernel) t9
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t10 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 91 91 2663 2796 62 = true := by decide +kernel
theorem h10 : Goal 1 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (42) 5196 91 91 2663 2796 62 (by decide +kernel) t10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t11 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5196 93 93 2721 2858 62 = true := by decide +kernel
theorem h11 : Goal 1 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 1 (44) 5196 93 93 2721 2858 62 (by decide +kernel) t11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t12 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5248 93 93 2951 3186 66 = true := by decide +kernel
theorem h12 : Goal 3 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (-44) 5248 93 93 2951 3186 66 (by decide +kernel) t12
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t13 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5248 91 91 2887 3118 66 = true := by decide +kernel
theorem h13 : Goal 3 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (-42) 5248 91 91 2887 3118 66 (by decide +kernel) t13
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t14 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5248 89 89 2823 3050 66 = true := by decide +kernel
theorem h14 : Goal 3 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (-40) 5248 89 89 2823 3050 66 (by decide +kernel) t14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t15 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5248 87 87 2759 2982 66 = true := by decide +kernel
theorem h15 : Goal 3 (-38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (-38) 5248 87 87 2759 2982 66 (by decide +kernel) t15
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t16 : trial ⟨true,⟨false, 58, (-2,2)⟩,⟨true, 182, (-2,-2)⟩⟩ (1215,58) (1215,-182) 7836 86 85 16568 18271 259 = true := by decide +kernel
theorem h16 : Goal 3 (20) := valid ⟨true,⟨false, 58, (-2,2)⟩,⟨true, 182, (-2,-2)⟩⟩ (1215,58) (1215,-182) 3 (20) 7836 86 85 16568 18271 259 (by decide +kernel) t16
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t17 : trial ⟨false,⟨true, 524, (-2,-2)⟩,⟨false, 34, (2,2)⟩⟩ (-524,1215) (34,-1215) 18540 120 119 63890 64283 575 = true := by decide +kernel
theorem h17 : Goal 3 (36) := valid ⟨false,⟨true, 524, (-2,-2)⟩,⟨false, 34, (2,2)⟩⟩ (-524,1215) (34,-1215) 3 (36) 18540 120 119 63890 64283 575 (by decide +kernel) t17
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t18 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5260 87 87 2808 3107 67 = true := by decide +kernel
theorem h18 : Goal 3 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (38) 5260 87 87 2808 3107 67 (by decide +kernel) t18
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t19 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5260 89 89 2872 3179 67 = true := by decide +kernel
theorem h19 : Goal 3 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (40) 5260 89 89 2872 3179 67 (by decide +kernel) t19
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t20 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5260 91 91 2936 3251 67 = true := by decide +kernel
theorem h20 : Goal 3 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (42) 5260 91 91 2936 3251 67 (by decide +kernel) t20
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t21 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5260 93 93 3000 3323 67 = true := by decide +kernel
theorem h21 : Goal 3 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 3 (44) 5260 93 93 3000 3323 67 (by decide +kernel) t21
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t22 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5300 93 93 3137 3558 70 = true := by decide +kernel
theorem h22 : Goal 5 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (-44) 5300 93 93 3137 3558 70 (by decide +kernel) t22
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t23 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5300 91 91 3069 3482 70 = true := by decide +kernel
theorem h23 : Goal 5 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (-42) 5300 91 91 3069 3482 70 (by decide +kernel) t23
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t24 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5308 87 87 2982 3455 71 = true := by decide +kernel
theorem h24 : Goal 5 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (38) 5308 87 87 2982 3455 71 (by decide +kernel) t24
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t25 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5308 89 89 3050 3535 71 = true := by decide +kernel
theorem h25 : Goal 5 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (40) 5308 89 89 3050 3535 71 (by decide +kernel) t25
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t26 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5308 91 91 3118 3615 71 = true := by decide +kernel
theorem h26 : Goal 5 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (42) 5308 91 91 3118 3615 71 (by decide +kernel) t26
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t27 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5308 93 93 3186 3695 71 = true := by decide +kernel
theorem h27 : Goal 5 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5 (44) 5308 93 93 3186 3695 71 (by decide +kernel) t27
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t28 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5352 93 93 3323 3930 74 = true := by decide +kernel
theorem h28 : Goal 7 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (-44) 5352 93 93 3323 3930 74 (by decide +kernel) t28
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t29 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7116 107 107 11103 11812 142 = true := by decide +kernel
theorem h29 : Goal 7 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (-40) 7116 107 107 11103 11812 142 (by decide +kernel) t29
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark30_0 : Trace := ⟨0x3000000000000000000000000000000000000000060000000000000000000000000000000000cc003b40000000000000000000000000000000004ce01e900000000000000000000000000000000021881b28000000000000000000000000000000006820feec00000000000000000000000000000000248d13e9000000000000000000000000000000301c479ba06000000000000000000000000000000635322cf7e0000000000000000000000000cc003b52210662be8000000000000000000000004ce01e9ec908fad0e0000000000000000000000021881b2b06e371bc9000000000000000000000006820feec39d15c12180000000000000000000000248d13e9028ffbe3c000000000000000000000001c479ba06b9a408c80000000000000000000000035322cf7e7df31f0a8000000000000000000000012210662be7f77efae00000000000000000000000ec908fad6931c924500000000000000000000000306e3727e19cb612d00000000000000000000000039d15c724a217c85800000000000000000000000028ffbd4e5394d84a000000000000000000000003b9a408ac895056a76800000000000000000000007df31f0020d253d8de0000000000000000000000d7f77efc991da441eb00000000000000000000004331c9257a43813dd8c000000000000000000000381cb612e911c1ce3210000000000000000000000a4217c85a84abc3cd8000000000000000000000001b94d849c13762dee28000000000000000000000505056a6e8450fab80e000000000000000000000239250d88e17a1db8a100000000000000000000008dda47de1049b6f3678000000000000000000000263814cdc412d90fe00000000000000000000000081c1e393504ccbad10000000000000000000000020abc44ba811bf48f08000000000000000000000083761dd8c08b30f5bd00000000000000000000002050f6bb8027f7e5a84000000000000000000000087a1bb8b004b48df920000000000000000000000209b5f36000de45fd30000000000000000000000082db8fe00005d5a670000000000000000000000038cc7ad100005007c400000000000000000000000e1ba30f08003df40a0000000000000000000000016b2e75bd000aeb1080000000000000000000000047f43da84001ce6870000000000000000000000022348df9200039021c00000000000000000000000b0e45fd3000018042000000000000000000000001ac55a6700000000f0000000000000000000000003f6007c4000000000000000000000000000000000089f40a0000000000000000000000000000000000182b10800000000000000000000000000000000034d06870000000000000000000000000000000000b40a21c00000000000000000000000000000000011ec442000000000000000000000000000000000072238f0000000000000000000000000000000000119b10000000000000000000000000000000000000cc8e000000000000000000000000000000000000196c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b106000000000000000000000000000000000000c8e0c0000000000000000000000000000000000016c568000000000000000000000000000000000003281e000000000000000000000000000000000000557d0000000000000000000000000000000000000ac8d000000000000000000000000000000000000175ca00000000000000000000000000000000000086c080000000000000000000000000000000000020744000000000000000000000000000000000000455d00000000000000000000000000000000000009bce00000000000000000000000000000000000017f180000000000000000000000000000000000002d2800000000000000000000000000000000000007520000000000000000000000000000000000000075e000000000000000000000000000000000000017b40000000000000000000000000000000000000357800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000cbe0000000000000000000000000000000000000173800000000000000000000000000000000000003408000000000000000000000000000000000000058e00000000000000000000000000000000000000f9000000000000000000000000000000000000001980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,198638,172734,0,1,0⟩

set_option maxRecDepth 16384 in
theorem partMark30_0 : Chain false 163 162 199445 (2*9107) ⟨0,199445,200541,0,0,0⟩ Mark30_0 :=
  segment false 163 162 199445 9107 ⟨0,199445,200541,0,0,0⟩ Mark30_0 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark30_1 : Trace := ⟨0x600000000000000000000000000000000000000027f3000000000000000000000000000000000000d003e0000000000000000000000000000000000657903400000000000000000000000000000030026403210000000000000000000000000000001e3112eef04000000000000000000000f000cc003b528709ec100000000000000000000042004ce01ece2709d94800000000000000000000380061881aa0f4e2c208000000000000000000000e1ff820fe1e8ab10c8e00000000000000000000010a348d13c1626dfdf1c000000000000000000000509fc79ba22e548f0d00000000000000000000002387b22cf7c94f1eb0680000000000000000000068c4db0662dc11e18f0e0000000000000000000024e50b88fac8ae276e19000000000000000000001c47876371bcec36f6a20000000000000000000005f70d115c0eccfabc7a40000000000000000000000e72ecfbe1751ad651a80000000000000000000014c290408ae2e74889360000000000000000000000239780f668babe4815c00000000000000000000085ec85aaae270b88c7f00000000000000000000048cf3a953568a1d16254000000000000000000001026bfc19526280341e900000000000000000000045c5867ee9cc60bec4e800000000000000000000167c6aac0c411428423c0000000000000000000002ac086e53b50d5c6f3200000000000000000000000b8ff763505954f3c080000000000000000000000f0fcc23e2762b5572a00000000000000000000002d8ee536129402bf258000000000000000000000078c3c4fa03ccb83730000000000000000000000038c243e37dd026559a000000000000000000000018b71d52ead29c52dd800000000000000000000008952affb2fe0d560f000000000000000000000002fe9b2a166dece63df6600000000000000000000045471610fd2816bbdd4c000000000000000000001fd5265fd0ff67dfee6e80000000000000000000044e9b14b7e086d27a2e20000000000000000000072b8b5f9a559ce15933100000000000000000000c8f674b5b127a5016c58000000000000000000004ca4f02dafcb01d7bf3a2000000000000000000020bb6137fa1833444f55cc00000000000000000008cd659efd5142292bccc50000000000000000000264627dc636ed1cc02536400000000000000000008fa2734bcb1555207b8e9000000000000000000021944e95480f78a65905a40000000000000000000a23b8dc27443251393297000000000000000000016093cad02e069050703e000000000000000000000c19114e80003f5c808a480000000000000000000a1f6da5f740287817b00e00000000000000000004a1b2efaef0122090a091000000000000000000016ee2f4cd2805a0593c270000000000000000000030234c868c00c006c548800000000000000000000601992ec80018006463380000000000000000000000302ee40000000cb8440000000000000000000000000a8100000000043e0000000000000000000000000488e000000000f00000000000000000000000000166c40000000000000000000000000000000000003f23800000000000000000000000000000000000065b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b106000000000000000000000000000000000000c8e0c0000000000000000000000000000000000016c568000000000000000000000000000000000003281e000000000000000000000000000000000000557d0000000000000000000000000000000000000ac8d000000000000000000000000000000000000175ca00000000000000000000000000000000000086c080000000000000000000000000000000000020744000000000000000000000000000000000000455d00000000000000000000000000000000000009bce00000000000000000000000000000000000017f180000000000000000000000000000000000002d2800000000000000000000000000000000000007520000000000000000000000000000000000000075e000000000000000000000000000000000000017b40000000000000000000000000000000000000357800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c3e0000000000000000000000000000000000000163800000000000000000000000000000000000003e400000000000000000000000000000000000000660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,196499,115527,0,1,0⟩

set_option maxRecDepth 16384 in
theorem partMark30_1 : Chain false 163 162 199445 (2*9107) Mark30_0 Mark30_1 :=
  segment false 163 162 199445 9107 Mark30_0 Mark30_1 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark30_2 : Trace := ⟨0xc0000000000000000000000000000000000000019800000000000000000000000000000000000000bc100000600000000000000000000000000000007a7c000027f3000000000000000000000000000018b70000d003e0000000000000000000007e000004dca0065790340000000000000000000020403333901802640321000000000000000000001c08127ebfea3112eef04000000000000000000005220e33724e528709ec10000000000000000000002d02990e0bee2709d94800000000000000000000357351f57afcf4e2c20800000000000000000000132424265d178ab10c8e000000000000000000000f83ec8baa22626dfdf1c000000000000000000003909847c791ee548f0d00000000000000000000005b87b24d46294f1eb0680000000000000000000064c4db0e428c11e18f0e000000000000000000002ee50b892afc2ee76e1900000000000000000000120787637d93c76ef6a20000000000000000000005ad0d115c010af0bc7a400000000000000000000741b2ecfbe0c466d651a800000000000000000002219090408afcd570893600000000000000000001c9ef1780f66938644815c000000000000000000056840c85aaae44b688c7f0000000000000000001866e3cba953576621162540000000000000000009eb06bffc19527737141e90000000000000000004066c79067ee9d326c6c4e80000000000000000011dd9beaaac0c45096d423c0000000000000000005fb3ac086e5385546bef3200000000000000000012eaec4bf76364b3169fc0800000000000000000053fc22acc23f09f2f4032a0000000000000000001efdc3f2e533e12a14e82580000000000000000019c310e8284760f91180730000000000000000000abee35ef9dc6bea20b939a000000000000000000752c9426f993cbcb593ddd8000000000000000001beae7070ba7f6febfb38f00000000000000000005ed2e1d741e19fc2e8afdf6600000000000000001b78c225cf85fabfa273bdd4c00000000000000000fd3f84d3c440e6f122fee6e8000000000000000061bd7d63622332cf9147a2e200000000000000005e83ce7712b27fcb5f399331000000000000000023a922008743dfbc9ba66c5800000000000000001106f79770aeafd501703f3a2000000000000000058c8500447db8db0a981f55cc0000000000000000d737cd92078dbd3d135fccc500000000000000001cd1402b7b13a009c8d825364000000000000000010c043a91984942483f3b8e900000000000000000833d1c0350258cdba62105a400000000000000002a8250309f35f798a4ab82970000000000000000047608607d734d1c16a60d3e0000000000000000002609c8481362e4876635ca480000000000000000365d8e15a60999291c09d00e000000000000000009e2289a01e0edd2000e9091000000000000000002540d3cda07fda5b2be2227000000000000000000a6fc6dfc055ef0c1a868488000000000000000001e64681932cb80187c115338000000000000000003fc264f675ce00071ad1c4400000000000000000015e06f8b869800167a5e3e0000000000000000000409d486d6c8000424eff00000000000000000000252cce4a248400160098000000000000000000000919f9fcc3070003e0400000000000000000000002509ec3b084800067e00000000000000000000000863e63baf2600000000000000000000000000000127bfc140ec400000000000000000000000000000304935de72380000000000000000000000000000002021a865b100000000000000000000000000000008f10000c8e000000000000000000000000000000128aad016c40000000000000000000000000000003ed27c03238000000000000000000000000000000068ba005b100000000000000000000000000000001c23000c8e000000000000000000000000000000041a00016c40000000000000000000000000000000240000323800000000000000000000000000000007800005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b106000000000000000000000000000000000000c8e0c0000000000000000000000000000000000016c568000000000000000000000000000000000003281e000000000000000000000000000000000000557d0000000000000000000000000000000000000ac8d000000000000000000000000000000000000175ca00000000000000000000000000000000000086c080000000000000000000000000000000000020744000000000000000000000000000000000000455d00000000000000000000000000000000000009bce00000000000000000000000000000000000017f180000000000000000000000000000000000002d2800000000000000000000000000000000000007520000000000000000000000000000000000000075e000000000000000000000000000000000000017b40000000000000000000000000000000000000357800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c40000000000000000000000000000000000000323800000000000000000000000000000000000005b100000000000000000000000000000000000000c8e000000000000000000000000000000000000016c4000000000000000000000000000000000000032f8000000000000000000000000000000000000051e00000000000000000000000000000000000000dd00000000000000000000000000000000000000118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,199912,57990,1,1,0⟩

set_option maxRecDepth 16384 in
theorem partMark30_2 : Chain false 163 162 199445 (2*9107) Mark30_1 Mark30_2 :=
  segment false 163 162 199445 9107 Mark30_1 Mark30_2 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h30 : Goal 7 (-38) :=
  complete ⟨false,⟨false, 44, (2,2)⟩,⟨true, 1215, (-2,-2)⟩⟩ (44,-1215) (-1215,1215) 7 (-38) 27321 9107 163 162 199445 200541 1275 Mark30_2 (by decide +kernel) (composeY (t:=54642) (composeY (t:=36428) partMark30_0 partMark30_1 rfl) partMark30_2 rfl) (by decide +kernel)
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t31 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6632 92 92 3654 4268 86 = true := by decide +kernel
theorem h31 : Goal 7 (-30) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (-30) 6632 92 92 3654 4268 86 (by decide +kernel) t31
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t32 : trial ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 6080 83 83 4672 5287 95 = true := by decide +kernel
theorem h32 : Goal 7 (34) := valid ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 7 (34) 6080 83 83 4672 5287 95 (by decide +kernel) t32
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t33 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5356 85 85 2999 3630 74 = true := by decide +kernel
theorem h33 : Goal 7 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (36) 5356 85 85 2999 3630 74 (by decide +kernel) t33
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t34 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5356 87 87 3069 3716 74 = true := by decide +kernel
theorem h34 : Goal 7 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (38) 5356 87 87 3069 3716 74 (by decide +kernel) t34
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t35 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5356 89 89 3139 3802 74 = true := by decide +kernel
theorem h35 : Goal 7 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (40) 5356 89 89 3139 3802 74 (by decide +kernel) t35
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t36 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5356 91 91 3209 3888 74 = true := by decide +kernel
theorem h36 : Goal 7 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (42) 5356 91 91 3209 3888 74 (by decide +kernel) t36
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t37 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5356 93 93 3279 3974 74 = true := by decide +kernel
theorem h37 : Goal 7 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7 (44) 5356 93 93 3279 3974 74 (by decide +kernel) t37
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t38 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6368 93 93 7043 7836 116 = true := by decide +kernel
theorem h38 : Goal 9 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (-44) 6368 93 93 7043 7836 116 (by decide +kernel) t38
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t39 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5432 91 91 3615 4392 80 = true := by decide +kernel
theorem h39 : Goal 9 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (-42) 5432 91 91 3615 4392 80 (by decide +kernel) t39
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t40 : trial ⟨false,⟨false, 31, (2,2)⟩,⟨true, 503, (-2,-2)⟩⟩ (31,-1215) (-503,1215) 17916 136 135 69595 70770 552 = true := by decide +kernel
theorem h40 : Goal 9 (-40) := valid ⟨false,⟨false, 31, (2,2)⟩,⟨true, 503, (-2,-2)⟩⟩ (31,-1215) (-503,1215) 9 (-40) 17916 136 135 69595 70770 552 (by decide +kernel) t40
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t41 : trial ⟨false,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (-22,1215) (-22,1215) 15868 144 143 39396 40665 336 = true := by decide +kernel
theorem h41 : Goal 9 (-18) := valid ⟨false,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (-22,1215) (-22,1215) 9 (-18) 15868 144 143 39396 40665 336 (by decide +kernel) t41
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t42 : trial ⟨true,⟨false, 24, (2,2)⟩,⟨true, 127, (-2,-2)⟩⟩ (-1215,24) (1215,-127) 5868 103 102 14058 13659 170 = true := by decide +kernel
theorem h42 : Goal 9 (-4) := valid ⟨true,⟨false, 24, (2,2)⟩,⟨true, 127, (-2,-2)⟩⟩ (-1215,24) (1215,-127) 9 (-4) 5868 103 102 14058 13659 170 (by decide +kernel) t42
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t43 : trial ⟨true,⟨false, 14, (-2,2)⟩,⟨true, 40, (2,-2)⟩⟩ (1215,14) (-1215,-40) 1388 54 54 2662 2779 71 = true := by decide +kernel
theorem h43 : Goal 9 (2) := valid ⟨true,⟨false, 14, (-2,2)⟩,⟨true, 40, (2,-2)⟩⟩ (1215,14) (-1215,-40) 9 (2) 1388 54 54 2662 2779 71 (by decide +kernel) t43
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t44 : trial ⟨true,⟨false, 40, (2,2)⟩,⟨true, 106, (2,-2)⟩⟩ (-1215,40) (-1215,-106) 10400 124 124 14314 16803 165 = true := by decide +kernel
theorem h44 : Goal 9 (20) := valid ⟨true,⟨false, 40, (2,2)⟩,⟨true, 106, (2,-2)⟩⟩ (-1215,40) (-1215,-106) 9 (20) 10400 124 124 14314 16803 165 (by decide +kernel) t44
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t45 : trial ⟨false,⟨false, 44, (2,2)⟩,⟨true, 127, (-2,-2)⟩⟩ (44,-1215) (-127,1215) 8204 112 111 15282 16315 188 = true := by decide +kernel
theorem h45 : Goal 9 (34) := valid ⟨false,⟨false, 44, (2,2)⟩,⟨true, 127, (-2,-2)⟩⟩ (44,-1215) (-127,1215) 9 (34) 8204 112 111 15282 16315 188 (by decide +kernel) t45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t46 : trial ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 6060 85 85 4614 5415 95 = true := by decide +kernel
theorem h46 : Goal 9 (36) := valid ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 9 (36) 6060 85 85 4614 5415 95 (by decide +kernel) t46
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t47 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5404 87 87 3243 4064 78 = true := by decide +kernel
theorem h47 : Goal 9 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (38) 5404 87 87 3243 4064 78 (by decide +kernel) t47
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t48 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5404 89 89 3317 4158 78 = true := by decide +kernel
theorem h48 : Goal 9 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (40) 5404 89 89 3317 4158 78 (by decide +kernel) t48
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t49 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5404 91 91 3391 4252 78 = true := by decide +kernel
theorem h49 : Goal 9 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (42) 5404 91 91 3391 4252 78 (by decide +kernel) t49
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t50 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5404 93 93 3465 4346 78 = true := by decide +kernel
theorem h50 : Goal 9 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 9 (44) 5404 93 93 3465 4346 78 (by decide +kernel) t50
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t51 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5456 93 93 3695 4674 82 = true := by decide +kernel
theorem h51 : Goal 11 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (-44) 5456 93 93 3695 4674 82 (by decide +kernel) t51
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t52 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5468 85 85 3424 4395 83 = true := by decide +kernel
theorem h52 : Goal 11 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (36) 5468 85 85 3424 4395 83 (by decide +kernel) t52
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t53 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5468 87 87 3504 4499 83 = true := by decide +kernel
theorem h53 : Goal 11 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (38) 5468 87 87 3504 4499 83 (by decide +kernel) t53
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t54 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5468 89 89 3584 4603 83 = true := by decide +kernel
theorem h54 : Goal 11 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (40) 5468 89 89 3584 4603 83 (by decide +kernel) t54
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t55 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5468 91 91 3664 4707 83 = true := by decide +kernel
theorem h55 : Goal 11 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (42) 5468 91 91 3664 4707 83 (by decide +kernel) t55
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t56 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5468 93 93 3744 4811 83 = true := by decide +kernel
theorem h56 : Goal 11 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 11 (44) 5468 93 93 3744 4811 83 (by decide +kernel) t56
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t57 : trial ⟨true,⟨true, 67, (-2,-2)⟩,⟨true, 67, (-2,-2)⟩⟩ (1215,-67) (1215,-67) 9500 144 143 25092 18813 199 = true := by decide +kernel
theorem h57 : Goal 13 (-44) := valid ⟨true,⟨true, 67, (-2,-2)⟩,⟨true, 67, (-2,-2)⟩⟩ (1215,-67) (1215,-67) 13 (-44) 9500 144 143 25092 18813 199 (by decide +kernel) t57
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t58 : trial ⟨true,⟨false, 38, (-2,2)⟩,⟨true, 357, (-2,-2)⟩⟩ (1215,38) (1215,-357) 15316 180 179 66322 60249 415 = true := by decide +kernel
theorem h58 : Goal 13 (-34) := valid ⟨true,⟨false, 38, (-2,2)⟩,⟨true, 357, (-2,-2)⟩⟩ (1215,38) (1215,-357) 13 (-34) 15316 180 179 66322 60249 415 (by decide +kernel) t58
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t59 : trial ⟨false,⟨true, 98, (-2,2)⟩,⟨true, 98, (-2,2)⟩⟩ (-98,-1215) (-98,-1215) 12444 85 86 18731 19821 262 = true := by decide +kernel
theorem h59 : Goal 13 (-28) := valid ⟨false,⟨true, 98, (-2,2)⟩,⟨true, 98, (-2,2)⟩⟩ (-98,-1215) (-98,-1215) 13 (-28) 12444 85 86 18731 19821 262 (by decide +kernel) t59
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t60 : trial ⟨false,⟨false, 312, (2,2)⟩,⟨true, 23, (-2,-2)⟩⟩ (312,-1215) (-23,1215) 16084 145 144 4445 6299 350 = true := by decide +kernel
theorem h60 : Goal 13 (-18) := valid ⟨false,⟨false, 312, (2,2)⟩,⟨true, 23, (-2,-2)⟩⟩ (312,-1215) (-23,1215) 13 (-18) 16084 145 144 4445 6299 350 (by decide +kernel) t60
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t61 : trial ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 5516 79 79 2315 3372 74 = true := by decide +kernel
theorem h61 : Goal 13 (30) := valid ⟨false,⟨true, 20, (-2,-2)⟩,⟨true, 20, (-2,-2)⟩⟩ (-20,1215) (-20,1215) 13 (30) 5516 79 79 2315 3372 74 (by decide +kernel) t61
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t62 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 83 83 3510 4623 87 = true := by decide +kernel
theorem h62 : Goal 13 (34) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (34) 5516 83 83 3510 4623 87 (by decide +kernel) t62
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t63 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 85 85 3594 4735 87 = true := by decide +kernel
theorem h63 : Goal 13 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (36) 5516 85 85 3594 4735 87 (by decide +kernel) t63
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t64 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 87 87 3678 4847 87 = true := by decide +kernel
theorem h64 : Goal 13 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (38) 5516 87 87 3678 4847 87 (by decide +kernel) t64
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t65 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 89 89 3762 4959 87 = true := by decide +kernel
theorem h65 : Goal 13 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (40) 5516 89 89 3762 4959 87 (by decide +kernel) t65
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t66 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 91 91 3846 5071 87 = true := by decide +kernel
theorem h66 : Goal 13 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (42) 5516 91 91 3846 5071 87 (by decide +kernel) t66
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t67 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5516 93 93 3930 5183 87 = true := by decide +kernel
theorem h67 : Goal 13 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 13 (44) 5516 93 93 3930 5183 87 (by decide +kernel) t67
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t68 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6532 93 93 7601 8952 128 = true := by decide +kernel
theorem h68 : Goal 15 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (-44) 6532 93 93 7601 8952 128 (by decide +kernel) t68
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t69 : trial ⟨false,⟨true, 172, (-2,-2)⟩,⟨false, 45, (2,-2)⟩⟩ (-172,1215) (45,1215) 9124 183 183 33281 35984 237 = true := by decide +kernel
theorem h69 : Goal 15 (-42) := valid ⟨false,⟨true, 172, (-2,-2)⟩,⟨false, 45, (2,-2)⟩⟩ (-172,1215) (45,1215) 15 (-42) 9124 183 183 33281 35984 237 (by decide +kernel) t69
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t70 : trial ⟨false,⟨false, 38, (2,2)⟩,⟨false, 38, (2,2)⟩⟩ (38,-1215) (38,-1215) 10656 110 109 3691 5304 413 = true := by decide +kernel
theorem h70 : Goal 15 (-22) := valid ⟨false,⟨false, 38, (2,2)⟩,⟨false, 38, (2,2)⟩⟩ (38,-1215) (38,-1215) 15 (-22) 10656 110 109 3691 5304 413 (by decide +kernel) t70
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t71 : trial ⟨true,⟨false, 166, (-2,2)⟩,⟨true, 21, (-2,-2)⟩⟩ (1215,166) (1215,-21) 8028 145 145 4451 8526 205 = true := by decide +kernel
theorem h71 : Goal 15 (28) := valid ⟨true,⟨false, 166, (-2,2)⟩,⟨true, 21, (-2,-2)⟩⟩ (1215,166) (1215,-21) 15 (28) 8028 145 145 4451 8526 205 (by decide +kernel) t71
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t72 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 81 81 3507 4754 90 = true := by decide +kernel
theorem h72 : Goal 15 (32) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (32) 5564 81 81 3507 4754 90 (by decide +kernel) t72
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t73 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 83 83 3593 4872 90 = true := by decide +kernel
theorem h73 : Goal 15 (34) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (34) 5564 83 83 3593 4872 90 (by decide +kernel) t73
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t74 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 85 85 3679 4990 90 = true := by decide +kernel
theorem h74 : Goal 15 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (36) 5564 85 85 3679 4990 90 (by decide +kernel) t74
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t75 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 87 87 3765 5108 90 = true := by decide +kernel
theorem h75 : Goal 15 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (38) 5564 87 87 3765 5108 90 (by decide +kernel) t75
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t76 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 89 89 3851 5226 90 = true := by decide +kernel
theorem h76 : Goal 15 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (40) 5564 89 89 3851 5226 90 (by decide +kernel) t76
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t77 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 91 91 3937 5344 90 = true := by decide +kernel
theorem h77 : Goal 15 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (42) 5564 91 91 3937 5344 90 (by decide +kernel) t77
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t78 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5564 93 93 4023 5462 90 = true := by decide +kernel
theorem h78 : Goal 15 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 15 (44) 5564 93 93 4023 5462 90 (by decide +kernel) t78
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t79 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6584 93 93 7787 9324 132 = true := by decide +kernel
theorem h79 : Goal 17 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (-44) 6584 93 93 7787 9324 132 (by decide +kernel) t79
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t80 : trial ⟨false,⟨true, 36, (-2,-2)⟩,⟨false, 48, (2,2)⟩⟩ (-36,1215) (48,-1215) 5580 89 89 4069 5542 101 = true := by decide +kernel
theorem h80 : Goal 17 (-40) := valid ⟨false,⟨true, 36, (-2,-2)⟩,⟨false, 48, (2,2)⟩⟩ (-36,1215) (48,-1215) 17 (-40) 5580 89 89 4069 5542 101 (by decide +kernel) t80
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t81 : trial ⟨false,⟨true, 36, (-2,-2)⟩,⟨true, 36, (-2,-2)⟩⟩ (-36,1215) (-36,1215) 16084 166 165 62179 64948 420 = true := by decide +kernel
theorem h81 : Goal 17 (-36) := valid ⟨false,⟨true, 36, (-2,-2)⟩,⟨true, 36, (-2,-2)⟩⟩ (-36,1215) (-36,1215) 17 (-36) 16084 166 165 62179 64948 420 (by decide +kernel) t81
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t82 : trial ⟨false,⟨false, 193, (2,2)⟩,⟨true, 25, (-2,-2)⟩⟩ (193,-1215) (-25,1215) 11988 155 154 5057 7641 235 = true := by decide +kernel
theorem h82 : Goal 17 (-34) := valid ⟨false,⟨false, 193, (2,2)⟩,⟨true, 25, (-2,-2)⟩⟩ (193,-1215) (-25,1215) 17 (-34) 11988 155 154 5057 7641 235 (by decide +kernel) t82
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t83 : trial ⟨true,⟨true, 26, (2,-2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,-26) (-1215,-26) 15276 155 156 54605 58054 410 = true := by decide +kernel
theorem h83 : Goal 17 (22) := valid ⟨true,⟨true, 26, (2,-2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,-26) (-1215,-26) 17 (22) 15276 155 156 54605 58054 410 (by decide +kernel) t83
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t84 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 83 83 3759 5204 94 = true := by decide +kernel
theorem h84 : Goal 17 (34) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (34) 5612 83 83 3759 5204 94 (by decide +kernel) t84
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t85 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 85 85 3849 5330 94 = true := by decide +kernel
theorem h85 : Goal 17 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (36) 5612 85 85 3849 5330 94 (by decide +kernel) t85
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t86 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 87 87 3939 5456 94 = true := by decide +kernel
theorem h86 : Goal 17 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (38) 5612 87 87 3939 5456 94 (by decide +kernel) t86
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t87 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 89 89 4029 5582 94 = true := by decide +kernel
theorem h87 : Goal 17 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (40) 5612 89 89 4029 5582 94 (by decide +kernel) t87
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t88 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 91 91 4119 5708 94 = true := by decide +kernel
theorem h88 : Goal 17 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (42) 5612 91 91 4119 5708 94 (by decide +kernel) t88
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t89 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5612 93 93 4209 5834 94 = true := by decide +kernel
theorem h89 : Goal 17 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 17 (44) 5612 93 93 4209 5834 94 (by decide +kernel) t89
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t90 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6636 95 95 8145 9906 136 = true := by decide +kernel
theorem h90 : Goal 19 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (-44) 6636 95 95 8145 9906 136 (by decide +kernel) t90
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t91 : trial ⟨true,⟨true, 64, (-2,-2)⟩,⟨true, 64, (-2,-2)⟩⟩ (1215,-64) (1215,-64) 7760 148 147 15724 9569 131 = true := by decide +kernel
theorem h91 : Goal 19 (-42) := valid ⟨true,⟨true, 64, (-2,-2)⟩,⟨true, 64, (-2,-2)⟩⟩ (1215,-64) (1215,-64) 19 (-42) 7760 148 147 15724 9569 131 (by decide +kernel) t91
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t92 : trial ⟨true,⟨true, 73, (-2,-2)⟩,⟨false, 32, (-2,2)⟩⟩ (1215,-73) (1215,32) 7148 156 156 13053 6832 124 = true := by decide +kernel
theorem h92 : Goal 19 (-40) := valid ⟨true,⟨true, 73, (-2,-2)⟩,⟨false, 32, (-2,2)⟩⟩ (1215,-73) (1215,32) 19 (-40) 7148 156 156 13053 6832 124 (by decide +kernel) t92
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t93 : trial ⟨true,⟨true, 55, (-2,-2)⟩,⟨false, 116, (-2,2)⟩⟩ (1215,-55) (1215,116) 7684 126 127 8273 3974 191 = true := by decide +kernel
theorem h93 : Goal 19 (-34) := valid ⟨true,⟨true, 55, (-2,-2)⟩,⟨false, 116, (-2,2)⟩⟩ (1215,-55) (1215,116) 19 (-34) 7684 126 127 8273 3974 191 (by decide +kernel) t93
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t94 : trial ⟨true,⟨false, 26, (-2,2)⟩,⟨true, 114, (2,-2)⟩⟩ (1215,26) (-1215,-114) 4356 57 58 7030 6005 157 = true := by decide +kernel
theorem h94 : Goal 19 (-18) := valid ⟨true,⟨false, 26, (-2,2)⟩,⟨true, 114, (2,-2)⟩⟩ (1215,26) (-1215,-114) 19 (-18) 4356 57 58 7030 6005 157 (by decide +kernel) t94
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t95 : trial ⟨true,⟨false, 93, (2,2)⟩,⟨true, 32, (-2,-2)⟩⟩ (-1215,93) (1215,-32) 4660 90 89 3712 2841 146 = true := by decide +kernel
theorem h95 : Goal 19 (-10) := valid ⟨true,⟨false, 93, (2,2)⟩,⟨true, 32, (-2,-2)⟩⟩ (-1215,93) (1215,-32) 19 (-10) 4660 90 89 3712 2841 146 (by decide +kernel) t95
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t96 : trial ⟨true,⟨false, 31, (-2,2)⟩,⟨false, 31, (-2,2)⟩⟩ (1215,31) (1215,31) 4332 84 84 954 1477 87 = true := by decide +kernel
theorem h96 : Goal 19 (6) := valid ⟨true,⟨false, 31, (-2,2)⟩,⟨false, 31, (-2,2)⟩⟩ (1215,31) (1215,31) 19 (6) 4332 84 84 954 1477 87 (by decide +kernel) t96
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t97 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5676 87 87 4202 5891 99 = true := by decide +kernel
theorem h97 : Goal 19 (36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (36) 5676 87 87 4202 5891 99 (by decide +kernel) t97
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t98 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5676 89 89 4298 6027 99 = true := by decide +kernel
theorem h98 : Goal 19 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (38) 5676 89 89 4298 6027 99 (by decide +kernel) t98
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t99 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5676 91 91 4394 6163 99 = true := by decide +kernel
theorem h99 : Goal 19 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (40) 5676 91 91 4394 6163 99 (by decide +kernel) t99
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t100 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5676 93 93 4490 6299 99 = true := by decide +kernel
theorem h100 : Goal 19 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (42) 5676 93 93 4490 6299 99 (by decide +kernel) t100
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t101 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5676 95 95 4586 6435 99 = true := by decide +kernel
theorem h101 : Goal 19 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 19 (44) 5676 95 95 4586 6435 99 (by decide +kernel) t101
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t102 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6672 97 97 8511 10504 140 = true := by decide +kernel
theorem h102 : Goal 21 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 21 (-44) 6672 97 97 8511 10504 140 (by decide +kernel) t102
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t103 : trial ⟨true,⟨true, 78, (-2,-2)⟩,⟨false, 32, (-2,2)⟩⟩ (1215,-78) (1215,32) 7288 163 163 14454 7629 129 = true := by decide +kernel
theorem h103 : Goal 21 (-42) := valid ⟨true,⟨true, 78, (-2,-2)⟩,⟨false, 32, (-2,2)⟩⟩ (1215,-78) (1215,32) 21 (-42) 7288 163 163 14454 7629 129 (by decide +kernel) t103
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t104 : trial ⟨false,⟨true, 29, (-2,-2)⟩,⟨true, 29, (-2,-2)⟩⟩ (-29,1215) (-29,1215) 18648 134 133 59332 62093 514 = true := by decide +kernel
theorem h104 : Goal 21 (-32) := valid ⟨false,⟨true, 29, (-2,-2)⟩,⟨true, 29, (-2,-2)⟩⟩ (-29,1215) (-29,1215) 21 (-32) 18648 134 133 59332 62093 514 (by decide +kernel) t104
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t105 : trial ⟨true,⟨false, 185, (-2,2)⟩,⟨true, 20, (2,-2)⟩⟩ (1215,185) (-1215,-20) 11472 125 126 3413 5450 222 = true := by decide +kernel
theorem h105 : Goal 21 (16) := valid ⟨true,⟨false, 185, (-2,2)⟩,⟨true, 20, (2,-2)⟩⟩ (1215,185) (-1215,-20) 21 (16) 11472 125 126 3413 5450 222 (by decide +kernel) t105
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t106 : trial ⟨false,⟨false, 48, (2,-2)⟩,⟨true, 17, (-2,2)⟩⟩ (48,1215) (-17,-1215) 5872 110 111 2997 5352 85 = true := by decide +kernel
theorem h106 : Goal 21 (24) := valid ⟨false,⟨false, 48, (2,-2)⟩,⟨true, 17, (-2,2)⟩⟩ (48,1215) (-17,-1215) 21 (24) 5872 110 111 2997 5352 85 (by decide +kernel) t106
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t107 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5724 91 91 4578 6527 103 = true := by decide +kernel
theorem h107 : Goal 21 (38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 21 (38) 5724 91 91 4578 6527 103 (by decide +kernel) t107
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t108 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5724 93 93 4678 6671 103 = true := by decide +kernel
theorem h108 : Goal 21 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 21 (40) 5724 93 93 4678 6671 103 (by decide +kernel) t108
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t109 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5724 95 95 4778 6815 103 = true := by decide +kernel
theorem h109 : Goal 21 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 21 (42) 5724 95 95 4778 6815 103 (by decide +kernel) t109
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t110 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5724 97 97 4878 6959 103 = true := by decide +kernel
theorem h110 : Goal 21 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 21 (44) 5724 97 97 4878 6959 103 (by decide +kernel) t110
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t111 : trial ⟨false,⟨false, 43, (2,2)⟩,⟨true, 521, (-2,-2)⟩⟩ (43,-1215) (-521,1215) 18380 154 153 81429 84904 583 = true := by decide +kernel
theorem h111 : Goal 23 (-44) := valid ⟨false,⟨false, 43, (2,2)⟩,⟨true, 521, (-2,-2)⟩⟩ (43,-1215) (-521,1215) 23 (-44) 18380 154 153 81429 84904 583 (by decide +kernel) t111
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t112 : trial ⟨false,⟨true, 114, (-2,-2)⟩,⟨false, 53, (2,2)⟩⟩ (-114,1215) (53,-1215) 7608 125 125 15475 18308 185 = true := by decide +kernel
theorem h112 : Goal 23 (-42) := valid ⟨false,⟨true, 114, (-2,-2)⟩,⟨false, 53, (2,2)⟩⟩ (-114,1215) (53,-1215) 23 (-42) 7608 125 125 15475 18308 185 (by decide +kernel) t112
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark113_0 : Trace := ⟨0x330000000000000000000000000000000000000000000000004f800000000000000000000000000000000000000000000000e3400000000000000000000000000000000000000000000000c160000000000000000000000000000000000000000000000079d000000000000000000000000000000000000000000000003e98000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b730000000000000000000000000000000000000000000000e24f8000000000000000000000000000000000000000000000460340000000000000000000000000000000000000000000003d784000000000000000000000000000000000000000000000170840000000000000000000000000000000000000000000000b0920000000000000000000000000000000000000000000033fc22000000000000000000000000000000000000000000004c076f300000000000000000000000000000000000000000008339e498000000000000000000000000000000000000000000e47df69c000000000000000000000000000000000000000000e4d616cc000000000000000000000000000000000000000000f45c192800000000000000000000000000000000000000000042c591b07800000000000000000000000000000000000000003c775050840000000000000000000000000000000000000000819cce1bc200000000000000000000000000000000000000035343ff168200000000000000000000000000000000000000072c0cd30304000000000000000000000000000000000000000e2c3c5ab19c000000000000000000000000000000000000001f0953e371ca00000000000000000000000000000000000000381c9c504f6e000000000000000000000000000000000000003b49980991d4000000000000000000000000000000000000001691e579243500000000000000000000000000000000000000066edc7ad0470000000000000000000000000000000000000009c7ba59a849000000000000000000000000000000000000000fcec4d2c3110000000000000000000000000000000000000006d8667a4521000000000000000000000000000000000000007929ef14f5a1000000000000000000000000000000000000009bbf30d36be100000000000000000000000000000000000001c344e521f6710000000000000000000000000000000000000173db9b3131c20000000000000000000000000000000000000079553411f238000000000000000000000000000000000000009d40f97fe6f00000000000000000000000000000000000000080c970a93c3c0000000000000000000000000000000000000067764769f9e80000000000000000000000000000000000000014cab17fcd300000000000000000000000000000000000000012ff533d3380000000000000000000000000000000000000004c3bc367dc0000000000000000000000000000000000000000aa00fcdc340000000000000000000000000000000000000001b11e7bb36a0000000000000000000000000000000000000001f4d0257fa20000000000000000000000000000000000000000e0404ba0420000000000000000000000000000000000000000d40efa4fb200000000000000000000000000000000000000011019671ee200000000000000000000000000000000000000013e07d3b28200000000000000000000000000000000000000013b2a4787a4000000000000000000000000000000000000000120d47cd2380000000000000000000000000000000000003001aad762fb100000000000000000000000000000000000004fdb2bfdbe3690000000000000000000000000000000000000800c6ace4f30700000000000000000000000000000000000068a24291ad250300000000000000000000000000000000000c9fde26b87ec206000000000000000000000000000000000612458f2bbe4a7500000000000000000000000000000000000920802684c93a3ba0000000000000000000000000000000001da21315430e4ebbe00000000000000000000000000000000018571e62ec6fd85ba00000000000000000000000000000000007422d408849df917000000000000000000000000000000000017bfedc9727dde970000000000000000000000000000000001738800018de219b10000000000000000000000000000000003ff18d8d2b721a5f90000000000000000000000000000000002f06fb07ddc6d5541000000000000000000000000000000000063651211ca8ba6410000000000000000000000000000000000206fd582438c649200000000000000000000000000000000003cb772e5ff84bf6c0000000000000000000000000000000000229319594f71c000000000000000000000000000000000000328290bb420ae00000000000000000000000000000000000004a4a8c9bc29e7d0000000000000000000000000000000000008ed303f582d8c70000000000000000000000000000000000008702bbb188bb920000000000000000000000000000000000008e07719091d4cc000000000000000000000000000000000000957179b01638000000000000000000000000000000000000009bb0ef714c30000000000000000000000000000000000000008a1ed701c60000000000000000000000000000000000000000bd0ddc50800000000000000000000000000000000000000000936be6cf00000000000000000000000000000000000000000096dc7f00000000000000000000000000000000000000000000998f5a200000000000000000000000000000000000000000008dd1f3f0000000000000000000000000000000000000000001165cad800000000000000000000000000000000000000000013fa1f940000000000000000000000000000000000000000000969190b00000000000000000000000000000000000000000006f22fb800000000000000000000000000000000000000000000bab40e000000000000000000000000000000000000000000002803e2000000000000000000000000000000000000000000007be814000000000000000000000000000000000000000000005758840000000000000000000000000000000000000000000039cd0e000000000000000000000000000000000000000000001c810e0000000000000000000000000000000000000000000003008400000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,43057,5169,1,0,0⟩

set_option maxRecDepth 16384 in
theorem partMark113_0 : Chain false 201 200 6376 (2*10273) ⟨0,6376,10938,0,0,0⟩ Mark113_0 :=
  segment false 201 200 6376 10273 ⟨0,6376,10938,0,0,0⟩ Mark113_0 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark113_1 : Trace := ⟨0x300000000000000000000000000000000000000000000000007800000000000000000000000000000000000000000000000034000000000000000000000000000000000000000000000001d6000000000000000000000000000000000000000000000003dd000000000000000000000000000000000000000000000003e98000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b400000000000000000000000000000000000000000000000e260000000000000000000000000000000000000000000000046d000000000000000000000000000000000000000000000003898000000000000000000000000000000000000000000000011b730000000000000000000000000000000000000000000000e24f8000000000000000000000000000000000000000000000460340000000000000000000000000000000000000000000003d784000000000000000000000000000000000000000000000170840000000000000000000000000000000000000000000000b0920000000000000000000000000000000000000000000033fc22000000000000000000000000000000000000000000004c076f300000000000000000000000000000000000000000008339e498000000000000000000000000000000000000000000e47df69c000000000000000000000000000000000000000000e4d616cc000000000000000000000000000000000000000000f45c192800000000000000000000000000000000000000000042c591b07800000000000000000000000000000000000000003c775050840000000000000000000000000000000000000000819cce1bc200000000000000000000000000000000000000035343ff168200000000000000000000000000000000000000072c0cd30304000000000000000000000000000000000000000e2c3c5ab19c000000000000000000000000000000000000001f0953e371ca00000000000000000000000000000000000000381c9c504f6e000000000000000000000000000000000000003b49980991d4000000000000000000000000000000000000001691e579243500000000000000000000000000000000000000066edc7ad0470000000000000000000000000000000000000009c7ba59a849000000000000000000000000000000000000000fcec4d2c3110000000000000000000000000000000000000006d8667a4521000000000000000000000000000000000000007929ef14f5a1000000000000000000000000000000000000009bbf30d36be100000000000000000000000000000000000001c344e521f6710000000000000000000000000000000000000173db9b3131c20000000000000000000000000000000000000079553411f238000000000000000000000000000000000000009d40f97fe6f00000000000000000000000000000000000000080c970a93c3c0000000000000000000000000000000000000067764769f9e80000000000000000000000000000000000000014cab17ccd30000000000000000000000000000000000000001eff533dff8000000000000000000000000000000000000000523bc35c720000000000000000000000000000000000000000b100fb48620000000000000000000000000000000000000061bbe0f8df720000000000000000000000000000000000000031fe596900300000000000000000000000000000000000001728e998c7efb4000000000000000000000000000000000003cc4bdd0213d7fa00000000000000000000000000000000001f525179197ed66a18000000000000000000000000000000002beb619ad19aae140c00000000000000000000000000000000777a39419d57e7fe5a0000000000000000000000000000000067e8551919aa742f120000000000000000000000000000000611709e29103c429154000000000000000000000000000000091e82072c9c0c55cb700000000000000000000000000000001c0616f0ed500cb091fa00000000000000000000000000000017f8ac91ad6a731f70a800000000000000000000000000000000afe1d56e8b30dce90a000000000000000000000000000000c9b06de0bd152b7c193ac00000000000000000000000000001f33483344e90c1a07923200000000000000000000000000000a41f8a37327eab77997a100000000000000000000000000000565c4701c685c81b4b529000000000000000000000000000019c7876aac7a6d4002794900000000000000000000000000001b752bf9e4a31c334cb5d10000000000000000000000000000c6b19daad86aaf4450ca31000000000000000000000000000139edff216a7a2cb811c44100000000000000000000000000020b657cfc630f681065ebf20000000000000000000000000002438851390620a6aeec3a0c000000000000000000000000000239fddd6af119d1e56dee0000000000000000000000000000027bef972e3f119479300200000000000000000000000000000112dbb01c351bc70f7932000000000000000000000000000001016d90aad80c7233d1a400000000000000000000000000000131758af2136210c468bc000000000000000000000000000001c07c5ce5519d73a2340a000000000000000000000000000001fb3900ac28717093d152000000000000000000000000000000ba8683cb6e330c731d6a0000000000000000000000000000009942228d102038f9d2ea00000000000000000000000000000114eb822c435647a69532000000000000000000000000000001335764ede00aee234e380000000000000000000000000000012f494a27493c0f53b7ca000000000000000000000000000003f94a6e01d4815ec45a01000000000000000000000000000002dee597cef3010e526c1b8000000000000000000000000000002fe7c1d7a00315b2575b8000000000000000000000000000004e77bf68c003f96804e58000000000000000000000000000002d0996d200013726da90000000000000000000000000000000bcc062d40000f607e4f7a00000000000000000000000000000963a37a800005ec390fce00000000000000000000000000000a902dca00000727653d240000000000000000000000000000054a22a2000005e9414b580000000000000000000000000000048c61a4000007443673c000000000000000000000000000000c087240000007b3005e800000000000000000000000000000166e1c1a000003db003f00000000000000000000000000000017afa3ee00000384c0180000000000000000000000000000001208081400000240000000000000000000000000000000000015f2b88400000117d0000000000000000000000000000000000e970d0e000000f870000000000000000000000000000000000690010e0000001920000000000000000000000000000000000090008400000000c00000000000000000000000000000000000480078000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,122852,7786,0,0,0⟩

set_option maxRecDepth 16384 in
theorem partMark113_1 : Chain false 201 200 6376 (2*10273) Mark113_0 Mark113_1 :=
  segment false 201 200 6376 10273 Mark113_0 Mark113_1 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h113 : Goal 23 (-38) :=
  complete ⟨false,⟨false, 73, (2,2)⟩,⟨false, 73, (2,2)⟩⟩ (73,-1215) (73,-1215) 23 (-38) 20546 10274 201 200 6376 10938 1012 Mark113_1 (by decide +kernel) (composeY (t:=41092) partMark113_0 partMark113_1 rfl) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark114_0 : Trace := ⟨0xcfff30000000000000000000000000000000000000000000000000000000000000000000c801e4000000000000000000000000000000000000000000000000000000000000000000b000c700000000000000000000000000000000000000000000000000000000000000000042401280000000000000000000000000000000000000000000000000000000000000000080e00acc000000000000000000000000000000000000000000000000000000000000000073608225c00000000000000000000000000000000000000000000000000000000000000334a37b3940000000000000000000000000000000000000000000000000000000000000038e0ae69ba000000000000000000000000000000000000000000000000000000000000002ae2795f10400000000000000000000000000000000000000000000000000000000000001175fb67a37000000000000000000000000000000000000000000000000000000000000006ef8b6d5ae8000000000000000000000000000000000000000000000000000000000000070f288ed14000000000000000000000000000000000000000000000000000000000000004f60c8d8024000000000000000000000000000000000000000000000000000000000000048f10642d470000000000000000000000000000000000000000000000000000000000000247213968ce4000000000000000000000000000000000000000000000000000000000000088ed37d1447000000000000000000000000000000000000000000000000000000000000637b8136834e4000000000000000000000000000000000000000000000000000000000004029ef950d0470000000000000000000000000000000000000000000000000000000000046551846da54e400000000000000000000000000000000000000000000000000000000003a88de5f3e764700000000000000000000000000000000000000000000000000000000018a893c07f5894e4000000000000000000000000000000000000000000000000000000001858233a26ea06470000000000000000000000000000000000000000000000000000000044af728fcddd314e4000000000000000000000000000000000000000000000000000000069114961fadaa46470000000000000000000000000000000000000000000000000000000588f216554c84114e400000000000000000000000000000000000000000000000000000021bfeb246378a086470000000000000000000000000000000000000000000000000000001032d1fc6b2748414e40000000000000000000000000000000000000000000000000000008312cec4c2071a064700000000000000000000000000000000000000000000000000000026364f2857bcbe014e4000000000000000000000000000000000000000000000000000000543923abf2666006470000000000000000000000000000000000000000000000000000003a1115a10c6000014e4000000000000000000000000000000000000000000000000000003970c34d450000006470000000000000000000000000000000000000000000000000000003203160d640000014e4000000000000000000000000000000000000000000000000000000101dc505200000064700000000000000000000000000000000000000000000000000000004d08954a00000014e40000000000000000000000000000000000000000000000000000001a12f76a00000006470000000000000000000000000000000000000000000000000000781b86b4ec000000014e40000000000000000000000000000000000000000000000000004813c0922e0000000064700000000000000000000000000000000000000000000000000044f8f2166a8000000014e400000000000000000000000000000000000000000000000000210544652d0000000006470000000000000000000000000000000000000000000000000069414d61af81e00000014e4000000000000000000000000000000000000000000000000065c10e9d368108000000647000000000000000000000000000000000000000000000000059460c1be4840e00000014e4000000000000000000000000000000000000000000000000243589e7e56f8700000006470000000000000000000000000000000000000000000000000b6276a62cb6a1000000014e4000000000000000000000000000000000000000000000000115a805c70e428000000064700000000000000000000000000000000000000000000000004165671f7d6e2000000014e4000000000000000000000000000000000000000000000007a201c060e55b1000000006470000000000000000000000000000000000000000000000045a5ed45cd01208000000014e4000000000000000000000000000000000000000000000043648d61a38d8d40000000064700000000000000000000000000000000000000000000003409ea6e5ea11840000000014e400000000000000000000000000000000000000000000004601f87a20b6d800000000064700000000000000000000000000000000000000000000010605c87eed648000000000014e40000000000000000000000000000000000000000000014b57fb9467eba400000000006470000000000000000000000000000000000000000000008b11c82dc2e131800000000014e40000000000000000000000000000000000000000000028a07bf5b4a719c000000000064700000000000000000000000000000000000000000000131b5e1a70f5f44000000000014e4000000000000000000000000000000000000000000017bf38fa52ff95200000000000647000000000000000000000000000000000000000000017dbc2c86e37ab08000000000014e4000000000000000000000000000000000000000000153322597b422794000000000006470000000000000000000000000000000000000000000a0d9eb74e82a05c0000000000014e40000000000000000000000000000000000000000002982dc93654b21c000000000000647000000000000000000000000000000000000000000093bf50e7a3427000000000000014e4000000000000000000000000000000000000000000294ace963ec0c000000000000006470000000000000000000000000000000000000000001eb36298adc000000000000000014e4000000000000000000000000000000000000000000a44579310000000000000000000647000000000000000000000000000000000000000000459a347cd00000000000000000014e400000000000000000000000000000000000000000234f62c160000000000000000000647000000000000000000000000000000000000000000aac01441000000000000000000014e40000000000000000000000000000000000000000050380d96a00000000000000000006470000000000000000000000000000000000000000079e8002a4800000000000000000014e400000000000000000000000000000000000000003a29ef0b340000000000000000000647000000000000000000000000000000000000000008c31c0ccc000000000000000000014e400000000000000000000000000000000000000003f85200cc00000000000000000000647000000000000000000000000000000000000000000d6080000000000000000000000014e4000000000000000000000000000000000000000002f0400000000000000000000000064700000000000000000000000000000000000000000724200000000000000000000000014e40000000000000000000000000000000000000000200d00000000000000000000000006470000000000000000000000000000000000000000081f000000000000000000000000014e400000000000000000000000000000000000000003f30000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000064700000000000000000000000000000000000000000000000000000000000000000000014e400000000000000000000000000000000000000000000000000000000000000000000065f00000000000000000000000000000000000000000000000000000000000000000000015380000000000000000000000000000000000000000000000000000000000000000000006e8000000000000000000000000000000000000000000000000000000000000000000000168000000000000000000000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,129364,152603,1,1,0⟩

set_option maxRecDepth 16384 in
theorem partMark114_0 : Chain true 288 289 153166 (2*8478) ⟨0,153166,143363,0,0,0⟩ Mark114_0 :=
  segment true 288 289 153166 8478 ⟨0,153166,143363,0,0,0⟩ Mark114_0 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

def Mark114_1 : Trace := ⟨0xcfff30000000000000000000000000000000000000000000000000000000000000000000c801e4000000000000000000000000000000000000000000000000000000000000000000b000c700000000000000000000000000000000000000000000000000000000000000000042401280000000000000000000000000000000000000000000000000000000000000000080e00ac0000000000000000000000000000000000000000000000000000000000000000073608217200000000000000000000000000000000000000000000000000000000000000334a37b14c8000000000000000000000000000000000000000000000000000000000000038e0ae6843400000000000000000000000000000000000000000000000000000000000002ae2795f23e00000000000000000000000000000000000000000000000000000000000001175fb67ff2000000000000000000000000000000000000000000000000000000000000006ef8b6d44c0000000000000000000000000000000000000000000000000000000000000010f288ec7d400000000000000000000000000000000000000000000000000000000000000760c8d9f6fe0000000000000000000000000000000000000000000000000000000000000cf1064008608000000000000000000000000000000000000000000000000000000000000972139598f8200000000000000000000000000000000000000000000000000000000000088ed37d8ed2500000000000000000000000000000000000000000000000000000000000073b81375fded03c000000000000000000000000000000000000000000000000000000000009ef958621c0213000000000000000000000000000000000000000000000000000000002651846deb92ce12400000000000000000000000000000000000000000000000000000001e3de5f1a7e8cd14700000000000000000000000000000000000000000000000000000030913c07edfcbda5fe800000000000000000000000000000000000000000000000000000306993a244f1cb7e580000000000000000000000000000000000000000000000000000002d0b48fcce68f175e240000000000000000000000000000000000000000000000000000012f4ee1fafc445147df00000000000000000000000000000000000000000000000000000057a16554c87a17a532000000000000000000000000000000000000000000000000000000390b246371040c39aeb0c0000000000000000000000000000000000000000000000000003641fc6b222920971c1390000000000000000000000000000000000000000000000000002d2cec4c2011a231dc00040000000000000000000000000000000000000000000000000010a4f2857bb3e08e8a18c200000000000000000000000000000000000000000000000000045923ab9266602281b2110000000000000000000000000000000000000000000000000000e115ac346000088f1de6800000000000000000000000000000000000000000000000000040c34d8900000229ff378000000000000000000000000000000000000000000000000000203d9b82400000898c738000000000000000000000000000000000000000000000000000101c73b120000022597700000000000000000000000000000000000000000000000000001cdaec99200000088445c00000000000000000000000000000000000000000000000000001aa6faf20000002296aa000000000000000000000000000000000000000000000000000fc3c7bb9200000008bba800000000000000000000000000000000000000000000000000084de4522100000002325a0000000000000000000000000000000000000000000000000008e50e30a0400000008968000000000000000000000000000000000000000000000000000447b870ba2000000022f180000000000000000000000000000000000000000000000000676ef424f4900000000830980000000000000000000000000000000000000000000000006627f118042400000000c86e00000000000000000000000000000000000000000000000059907865120a00000005884100000000000000000000000000000000000000000000000026b47bdcc9ca00000003126e8000000000000000000000000000000000000000000000000ae525eec42c0000000076448000000000000000000000000000000000000000000000000210a211b2940000000153e738000000000000000000000000000000000000000000000003886048c46800000000e90f0fe00000000000000000000000000000000000000000000001c161ad662d00000000270c860800000000000000000000000000000000000000000000008081bfab78800000000c5883820000000000000000000000000000000000000000000000461ac76b05000000000031272500000000000000000000000000000000000000000000004170393e42c0000000000764ed000000000000000000000000000000000000000000000021bdf539d2c000000000153e9d80000000000000000000000000000000000000000000002d13d4ba1ea0000000000e90f0fe000000000000000000000000000000000000000000000d1219174c97000000000270c860800000000000000000000000000000000000000000000060d9b2a8710000000000c58838200000000000000000000000000000000000000000000425a92cbfe5800000000003127250000000000000000000000000000000000000000000017b10fa78a8100000000000764ed000000000000000000000000000000000000000000000994b6a8c3d44000000000153e9d800000000000000000000000000000000000000000002c20fe32bb9b20000000000e90f0fe00000000000000000000000000000000000000000025588451419850000000000270c86080000000000000000000000000000000000000000013f38d0d01cca80000000000c5883820000000000000000000000000000000000000000004bd8bc50104a80000000000031272500000000000000000000000000000000000000000051251194c7c84000000000000764ed00000000000000000000000000000000000000000031934eb1215c100000000000153e9d800000000000000000000000000000000000000000117d501e84308800000000000e90f0fe0000000000000000000000000000000000000000094699a0c410c800000000000270c86080000000000000000000000000000000000000000450378aa4547c000000000000c5883820000000000000000000000000000000000000000234c979bc0582000000000000031272500000000000000000000000000000000000000000aacc3d80066000000000000000764ed00000000000000000000000000000000000000000478c020000600000000000000153e9d800000000000000000000000000000000000000007033c800000000000000000000e90f0fe00000000000000000000000000000000000000038100000000000000000000000270c860800000000000000000000000000000000000000084000000000000000000000000c5883820000000000000000000000000000000000000003c00000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0fe00000000000000000000000000000000000000000000000000000000000000000270c860800000000000000000000000000000000000000000000000000000000000000000c5883820000000000000000000000000000000000000000000000000000000000000000003127250000000000000000000000000000000000000000000000000000000000000000000764ed000000000000000000000000000000000000000000000000000000000000000000153e9d8000000000000000000000000000000000000000000000000000000000000000000e90f0f800000000000000000000000000000000000000000000000000000000000000000270c862000000000000000000000000000000000000000000000000000000000000000000c5883b98000000000000000000000000000000000000000000000000000000000000000003127353800000000000000000000000000000000000000000000000000000000000000000764f7380000000000000000000000000000000000000000000000000000000000000000153e881400000000000000000000000000000000000000000000000000000000000000000e908f948000000000000000000000000000000000000000000000000000000000000000027229d0e00000000000000000000000000000000000000000000000000000000000000000c088145000000000000000000000000000000000000000000000000000000000000000000022a5c00000000000000000000000000000000000000000000000000000000000000000000efde8000000000000000000000000000000000000000000000000000000000000000000026932000000000000000000000000000000000000000000000000000000000000000000017669000000000000000000000000000000000000000000000000000000000000000000013ff10000000000000000000000000000000000000000000000000000000000000000000093eb0000000000000000000000000000000000000000000000000000000000000000000021d40000000000000000000000000000000000000000000000000000000000000000000051920000000000000000000000000000000000000000000000000000000000000000000047ab8000000000000000000000000000000000000000000000000000000000000000000071c8400000000000000000000000000000000000000000000000000000000000000000004690400000000000000000000000000000000000000000000000000000000000000000007127c000000000000000000000000000000000000000000000000000000000000000000046dc0000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d00000000000000000000000000000000000000000000000000000000000000000000071300000000000000000000000000000000000000000000000000000000000000000000046d0000000000000000000000000000000000000000000000000000000000000000000007d300000000000000000000000000000000000000000000000000000000000000000000039500000000000000000000000000000000000000000000000000000000000000000000008700000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,152322,95629,0,0,0⟩

set_option maxRecDepth 16384 in
theorem partMark114_1 : Chain true 288 289 153166 (2*8479) Mark114_0 Mark114_1 :=
  segment true 288 289 153166 8479 Mark114_0 Mark114_1 (by decide +kernel) (by decide +kernel)
end MovingAnt

namespace MovingAnt
open PackedAnt

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem h114 : Goal 23 (-34) :=
  complete ⟨true,⟨false, 25, (-2,2)⟩,⟨true, 524, (2,-2)⟩⟩ (1215,25) (-1215,-524) 23 (-34) 16957 8479 288 289 153166 143363 565 Mark114_1 (by decide +kernel) (composeY (t:=33914) partMark114_0 partMark114_1 rfl) (by decide +kernel)
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t115 : trial ⟨true,⟨false, 150, (2,2)⟩,⟨true, 56, (2,-2)⟩⟩ (-1215,150) (-1215,-56) 9200 152 151 9604 5097 224 = true := by decide +kernel
theorem h115 : Goal 23 (-30) := valid ⟨true,⟨false, 150, (2,2)⟩,⟨true, 56, (2,-2)⟩⟩ (-1215,150) (-1215,-56) 23 (-30) 9200 152 151 9604 5097 224 (by decide +kernel) t115
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t116 : trial ⟨false,⟨false, 239, (2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (239,1215) (-23,1215) 8544 97 98 2964 5190 280 = true := by decide +kernel
theorem h116 : Goal 23 (-28) := valid ⟨false,⟨false, 239, (2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (239,1215) (-23,1215) 23 (-28) 8544 97 98 2964 5190 280 (by decide +kernel) t116
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t117 : trial ⟨true,⟨false, 24, (-2,2)⟩,⟨true, 73, (-2,-2)⟩⟩ (1215,24) (1215,-73) 6484 77 77 6490 4665 116 = true := by decide +kernel
theorem h117 : Goal 23 (-24) := valid ⟨true,⟨false, 24, (-2,2)⟩,⟨true, 73, (-2,-2)⟩⟩ (1215,24) (1215,-73) 23 (-24) 6484 77 77 6490 4665 116 (by decide +kernel) t117
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t118 : trial ⟨false,⟨true, 23, (-2,2)⟩,⟨true, 23, (-2,2)⟩⟩ (-23,-1215) (-23,-1215) 4336 79 80 8714 10552 155 = true := by decide +kernel
theorem h118 : Goal 23 (-2) := valid ⟨false,⟨true, 23, (-2,2)⟩,⟨true, 23, (-2,2)⟩⟩ (-23,-1215) (-23,-1215) 23 (-2) 4336 79 80 8714 10552 155 (by decide +kernel) t118
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t119 : trial ⟨true,⟨false, 70, (-2,2)⟩,⟨false, 70, (-2,2)⟩⟩ (1215,70) (1215,70) 12988 116 117 2802 5399 222 = true := by decide +kernel
theorem h119 : Goal 23 (22) := valid ⟨true,⟨false, 70, (-2,2)⟩,⟨false, 70, (-2,2)⟩⟩ (1215,70) (1215,70) 23 (22) 12988 116 117 2802 5399 222 (by decide +kernel) t119
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t120 : trial ⟨true,⟨true, 38, (-2,-2)⟩,⟨false, 54, (-2,2)⟩⟩ (1215,-38) (1215,54) 6236 122 121 5927 9338 111 = true := by decide +kernel
theorem h120 : Goal 23 (28) := valid ⟨true,⟨true, 38, (-2,-2)⟩,⟨false, 54, (-2,2)⟩⟩ (1215,-38) (1215,54) 23 (28) 6236 122 121 5927 9338 111 (by decide +kernel) t120
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t121 : trial ⟨false,⟨true, 560, (-2,-2)⟩,⟨false, 65, (2,-2)⟩⟩ (-560,1215) (65,1215) 19220 153 152 87150 90676 645 = true := by decide +kernel
theorem h121 : Goal 23 (30) := valid ⟨false,⟨true, 560, (-2,-2)⟩,⟨false, 65, (2,-2)⟩⟩ (-560,1215) (65,1215) 23 (30) 19220 153 152 87150 90676 645 (by decide +kernel) t121
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t122 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5772 95 95 4875 7100 106 = true := by decide +kernel
theorem h122 : Goal 23 (40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 23 (40) 5772 95 95 4875 7100 106 (by decide +kernel) t122
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t123 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5772 97 97 4977 7250 106 = true := by decide +kernel
theorem h123 : Goal 23 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 23 (42) 5772 97 97 4977 7250 106 (by decide +kernel) t123
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t124 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5772 99 99 5079 7400 106 = true := by decide +kernel
theorem h124 : Goal 23 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 23 (44) 5772 99 99 5079 7400 106 (by decide +kernel) t124
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t125 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5820 101 101 5429 7910 110 = true := by decide +kernel
theorem h125 : Goal 25 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 25 (-44) 5820 101 101 5429 7910 110 (by decide +kernel) t125
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t126 : trial ⟨true,⟨true, 110, (2,-2)⟩,⟨false, 17, (2,2)⟩⟩ (-1215,-110) (-1215,17) 9412 120 121 14083 9268 144 = true := by decide +kernel
theorem h126 : Goal 25 (-40) := valid ⟨true,⟨true, 110, (2,-2)⟩,⟨false, 17, (2,2)⟩⟩ (-1215,-110) (-1215,17) 25 (-40) 9412 120 121 14083 9268 144 (by decide +kernel) t126
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t127 : trial ⟨true,⟨true, 274, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-274) (-1215,22) 11720 156 155 44509 39884 317 = true := by decide +kernel
theorem h127 : Goal 25 (-30) := valid ⟨true,⟨true, 274, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-274) (-1215,22) 25 (-30) 11720 156 155 44509 39884 317 (by decide +kernel) t127
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t128 : trial ⟨false,⟨false, 53, (2,-2)⟩,⟨true, 150, (-2,-2)⟩⟩ (53,1215) (-150,1215) 8572 148 147 23494 27141 221 = true := by decide +kernel
theorem h128 : Goal 25 (-28) := valid ⟨false,⟨false, 53, (2,-2)⟩,⟨true, 150, (-2,-2)⟩⟩ (53,1215) (-150,1215) 25 (-28) 8572 148 147 23494 27141 221 (by decide +kernel) t128
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t129 : trial ⟨true,⟨true, 38, (2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (-1215,-38) (1215,44) 8668 94 94 4361 3070 98 = true := by decide +kernel
theorem h129 : Goal 25 (-14) := valid ⟨true,⟨true, 38, (2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (-1215,-38) (1215,44) 25 (-14) 8668 94 94 4361 3070 98 (by decide +kernel) t129
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t130 : trial ⟨false,⟨true, 31, (-2,2)⟩,⟨false, 231, (2,2)⟩⟩ (-31,-1215) (231,-1215) 8744 134 133 5567 8880 282 = true := by decide +kernel
theorem h130 : Goal 25 (-12) := valid ⟨false,⟨true, 31, (-2,2)⟩,⟨false, 231, (2,2)⟩⟩ (-31,-1215) (231,-1215) 25 (-12) 8744 134 133 5567 8880 282 (by decide +kernel) t130
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t131 : trial ⟨true,⟨true, 165, (2,-2)⟩,⟨false, 30, (-2,2)⟩⟩ (-1215,-165) (1215,30) 8104 120 121 20798 20581 211 = true := by decide +kernel
theorem h131 : Goal 25 (-2) := valid ⟨true,⟨true, 165, (2,-2)⟩,⟨false, 30, (-2,2)⟩⟩ (-1215,-165) (1215,30) 25 (-2) 8104 120 121 20798 20581 211 (by decide +kernel) t131
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t132 : trial ⟨true,⟨true, 22, (2,-2)⟩,⟨true, 22, (2,-2)⟩⟩ (-1215,-22) (-1215,-22) 3564 81 81 5610 5797 90 = true := by decide +kernel
theorem h132 : Goal 25 (2) := valid ⟨true,⟨true, 22, (2,-2)⟩,⟨true, 22, (2,-2)⟩⟩ (-1215,-22) (-1215,-22) 25 (2) 3564 81 81 5610 5797 90 (by decide +kernel) t132
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t133 : trial ⟨false,⟨true, 216, (-2,-2)⟩,⟨false, 75, (2,2)⟩⟩ (-216,1215) (75,-1215) 9808 91 90 20350 22620 306 = true := by decide +kernel
theorem h133 : Goal 25 (20) := valid ⟨false,⟨true, 216, (-2,-2)⟩,⟨false, 75, (2,2)⟩⟩ (-216,1215) (75,-1215) 25 (20) 9808 91 90 20350 22620 306 (by decide +kernel) t133
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t134 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5820 99 99 5279 7796 110 = true := by decide +kernel
theorem h134 : Goal 25 (42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 25 (42) 5820 99 99 5279 7796 110 (by decide +kernel) t134
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t135 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5820 101 101 5385 7954 110 = true := by decide +kernel
theorem h135 : Goal 25 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 25 (44) 5820 101 101 5385 7954 110 (by decide +kernel) t135
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t136 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6840 103 103 9657 12394 152 = true := by decide +kernel
theorem h136 : Goal 27 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 27 (-44) 6840 103 103 9657 12394 152 (by decide +kernel) t136
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t137 : trial ⟨false,⟨true, 100, (-2,-2)⟩,⟨false, 57, (2,2)⟩⟩ (-100,1215) (57,-1215) 7244 111 111 12185 15140 174 = true := by decide +kernel
theorem h137 : Goal 27 (-42) := valid ⟨false,⟨true, 100, (-2,-2)⟩,⟨false, 57, (2,2)⟩⟩ (-100,1215) (57,-1215) 27 (-42) 7244 111 111 12185 15140 174 (by decide +kernel) t137
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t138 : trial ⟨false,⟨true, 46, (-2,-2)⟩,⟨false, 65, (2,-2)⟩⟩ (-46,1215) (65,1215) 8220 89 89 4781 7144 129 = true := by decide +kernel
theorem h138 : Goal 27 (-40) := valid ⟨false,⟨true, 46, (-2,-2)⟩,⟨false, 65, (2,-2)⟩⟩ (-46,1215) (65,1215) 27 (-40) 8220 89 89 4781 7144 129 (by decide +kernel) t138
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t139 : trial ⟨true,⟨true, 226, (-2,-2)⟩,⟨false, 68, (2,2)⟩⟩ (1215,-226) (-1215,68) 11132 114 113 26967 30158 314 = true := by decide +kernel
theorem h139 : Goal 27 (28) := valid ⟨true,⟨true, 226, (-2,-2)⟩,⟨false, 68, (2,2)⟩⟩ (1215,-226) (-1215,68) 27 (28) 11132 114 113 26967 30158 314 (by decide +kernel) t139
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t140 : trial ⟨true,⟨true, 116, (-2,-2)⟩,⟨false, 72, (-2,2)⟩⟩ (1215,-116) (1215,72) 8272 124 123 15697 19414 206 = true := by decide +kernel
theorem h140 : Goal 27 (30) := valid ⟨true,⟨true, 116, (-2,-2)⟩,⟨false, 72, (-2,2)⟩⟩ (1215,-116) (1215,72) 27 (30) 8272 124 123 15697 19414 206 (by decide +kernel) t140
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t141 : trial ⟨true,⟨true, 123, (-2,-2)⟩,⟨false, 74, (-2,2)⟩⟩ (1215,-123) (1215,74) 8444 126 125 16707 20734 214 = true := by decide +kernel
theorem h141 : Goal 27 (32) := valid ⟨true,⟨true, 123, (-2,-2)⟩,⟨false, 74, (-2,2)⟩⟩ (1215,-123) (1215,74) 27 (32) 8444 126 125 16707 20734 214 (by decide +kernel) t141
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t142 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5884 103 103 5802 8627 115 = true := by decide +kernel
theorem h142 : Goal 27 (44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 27 (44) 5884 103 103 5802 8627 115 (by decide +kernel) t142
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t143 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5924 105 105 6065 9066 118 = true := by decide +kernel
theorem h143 : Goal 29 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 29 (-44) 5924 105 105 6065 9066 118 (by decide +kernel) t143
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t144 : trial ⟨false,⟨true, 301, (-2,-2)⟩,⟨false, 64, (2,-2)⟩⟩ (-301,1215) (64,1215) 16824 183 182 56869 62115 385 = true := by decide +kernel
theorem h144 : Goal 29 (-32) := valid ⟨false,⟨true, 301, (-2,-2)⟩,⟨false, 64, (2,-2)⟩⟩ (-301,1215) (64,1215) 29 (-32) 16824 183 182 56869 62115 385 (by decide +kernel) t144
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t145 : trial ⟨true,⟨true, 281, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-281) (-1215,22) 11316 147 146 42973 39206 324 = true := by decide +kernel
theorem h145 : Goal 29 (-26) := valid ⟨true,⟨true, 281, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-281) (-1215,22) 29 (-26) 11316 147 146 42973 39206 324 (by decide +kernel) t145
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t146 : trial ⟨true,⟨true, 46, (2,-2)⟩,⟨true, 46, (2,-2)⟩⟩ (-1215,-46) (-1215,-46) 13484 97 98 36032 33709 399 = true := by decide +kernel
theorem h146 : Goal 29 (-24) := valid ⟨true,⟨true, 46, (2,-2)⟩,⟨true, 46, (2,-2)⟩⟩ (-1215,-46) (-1215,-46) 29 (-24) 13484 97 98 36032 33709 399 (by decide +kernel) t146
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t147 : trial ⟨true,⟨true, 275, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-275) (-1215,22) 11260 141 140 40375 37604 318 = true := by decide +kernel
theorem h147 : Goal 29 (-20) := valid ⟨true,⟨true, 275, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-275) (-1215,22) 29 (-20) 11260 141 140 40375 37604 318 (by decide +kernel) t147
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t148 : trial ⟨false,⟨false, 83, (2,2)⟩,⟨false, 83, (2,2)⟩⟩ (83,-1215) (83,-1215) 36348 185 184 43610 48932 494 = true := by decide +kernel
theorem h148 : Goal 29 (-14) := valid ⟨false,⟨false, 83, (2,2)⟩,⟨false, 83, (2,2)⟩⟩ (83,-1215) (83,-1215) 29 (-14) 36348 185 184 43610 48932 494 (by decide +kernel) t148
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t149 : trial ⟨false,⟨false, 126, (2,2)⟩,⟨true, 11, (-2,2)⟩⟩ (126,-1215) (-11,-1215) 7356 123 123 2619 6174 157 = true := by decide +kernel
theorem h149 : Goal 29 (-12) := valid ⟨false,⟨false, 126, (2,2)⟩,⟨true, 11, (-2,2)⟩⟩ (126,-1215) (-11,-1215) 29 (-12) 7356 123 123 2619 6174 157 (by decide +kernel) t149
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t150 : trial ⟨true,⟨true, 22, (-2,-2)⟩,⟨false, 82, (-2,2)⟩⟩ (1215,-22) (1215,82) 5180 100 101 3223 4262 124 = true := by decide +kernel
theorem h150 : Goal 29 (10) := valid ⟨true,⟨true, 22, (-2,-2)⟩,⟨false, 82, (-2,2)⟩⟩ (1215,-22) (1215,82) 29 (10) 5180 100 101 3223 4262 124 (by decide +kernel) t150
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t151 : trial ⟨false,⟨false, 118, (2,-2)⟩,⟨true, 31, (-2,-2)⟩⟩ (118,1215) (-31,1215) 8700 111 112 4244 7510 166 = true := by decide +kernel
theorem h151 : Goal 29 (18) := valid ⟨false,⟨false, 118, (2,-2)⟩,⟨true, 31, (-2,-2)⟩⟩ (118,1215) (-31,1215) 29 (18) 8700 111 112 4244 7510 166 (by decide +kernel) t151
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t152 : trial ⟨true,⟨false, 41, (-2,2)⟩,⟨true, 754, (-2,-2)⟩⟩ (1215,41) (1215,-754) 27620 131 130 100164 104613 833 = true := by decide +kernel
theorem h152 : Goal 29 (34) := valid ⟨true,⟨false, 41, (-2,2)⟩,⟨true, 754, (-2,-2)⟩⟩ (1215,41) (1215,-754) 29 (34) 27620 131 130 100164 104613 833 (by decide +kernel) t152
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t153 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5976 107 107 6395 9668 122 = true := by decide +kernel
theorem h153 : Goal 31 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 31 (-44) 5976 107 107 6395 9668 122 (by decide +kernel) t153
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t154 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 5976 105 105 6275 9488 122 = true := by decide +kernel
theorem h154 : Goal 31 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 31 (-42) 5976 105 105 6275 9488 122 (by decide +kernel) t154
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t155 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 7896 158 157 13235 18062 153 = true := by decide +kernel
theorem h155 : Goal 31 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 31 (-40) 7896 158 157 13235 18062 153 (by decide +kernel) t155
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t156 : trial ⟨true,⟨true, 215, (2,-2)⟩,⟨false, 23, (2,2)⟩⟩ (-1215,-215) (-1215,23) 9796 119 120 26686 22157 258 = true := by decide +kernel
theorem h156 : Goal 31 (-38) := valid ⟨true,⟨true, 215, (2,-2)⟩,⟨false, 23, (2,2)⟩⟩ (-1215,-215) (-1215,23) 31 (-38) 9796 119 120 26686 22157 258 (by decide +kernel) t156
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t157 : trial ⟨true,⟨false, 24, (2,2)⟩,⟨true, 104, (-2,-2)⟩⟩ (-1215,24) (1215,-104) 8496 135 134 15284 11027 148 = true := by decide +kernel
theorem h157 : Goal 31 (-32) := valid ⟨true,⟨false, 24, (2,2)⟩,⟨true, 104, (-2,-2)⟩⟩ (-1215,24) (1215,-104) 31 (-32) 8496 135 134 15284 11027 148 (by decide +kernel) t157
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t158 : trial ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 6884 148 147 11728 7349 104 = true := by decide +kernel
theorem h158 : Goal 31 (-30) := valid ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 31 (-30) 6884 148 147 11728 7349 104 (by decide +kernel) t158
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t159 : trial ⟨false,⟨false, 61, (2,2)⟩,⟨true, 92, (-2,2)⟩⟩ (61,-1215) (-92,-1215) 12048 143 144 14764 19200 172 = true := by decide +kernel
theorem h159 : Goal 31 (-28) := valid ⟨false,⟨false, 61, (2,2)⟩,⟨true, 92, (-2,2)⟩⟩ (61,-1215) (-92,-1215) 31 (-28) 12048 143 144 14764 19200 172 (by decide +kernel) t159
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t160 : trial ⟨true,⟨true, 40, (2,-2)⟩,⟨false, 144, (-2,2)⟩⟩ (-1215,-40) (1215,144) 7356 64 65 3029 1370 200 = true := by decide +kernel
theorem h160 : Goal 31 (-26) := valid ⟨true,⟨true, 40, (2,-2)⟩,⟨false, 144, (-2,2)⟩⟩ (-1215,-40) (1215,144) 31 (-26) 7356 64 65 3029 1370 200 (by decide +kernel) t160
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t161 : trial ⟨true,⟨true, 277, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-277) (-1215,22) 11316 145 144 41809 38672 320 = true := by decide +kernel
theorem h161 : Goal 31 (-22) := valid ⟨true,⟨true, 277, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-277) (-1215,22) 31 (-22) 11316 145 144 41809 38672 320 (by decide +kernel) t161
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t162 : trial ⟨true,⟨true, 273, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-273) (-1215,22) 11264 141 140 40093 37604 316 = true := by decide +kernel
theorem h162 : Goal 31 (-18) := valid ⟨true,⟨true, 273, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-273) (-1215,22) 31 (-18) 11264 141 140 40093 37604 316 (by decide +kernel) t162
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t163 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6028 109 109 6733 10286 126 = true := by decide +kernel
theorem h163 : Goal 33 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 33 (-44) 6028 109 109 6733 10286 126 (by decide +kernel) t163
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t164 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6104 107 107 7037 10526 130 = true := by decide +kernel
theorem h164 : Goal 33 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 33 (-42) 6104 107 107 7037 10526 130 (by decide +kernel) t164
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t165 : trial ⟨true,⟨true, 62, (-2,-2)⟩,⟨true, 62, (-2,-2)⟩⟩ (1215,-62) (1215,-62) 7764 160 159 16036 9709 125 = true := by decide +kernel
theorem h165 : Goal 33 (-40) := valid ⟨true,⟨true, 62, (-2,-2)⟩,⟨true, 62, (-2,-2)⟩⟩ (1215,-62) (1215,-62) 33 (-40) 7764 160 159 16036 9709 125 (by decide +kernel) t165
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t166 : trial ⟨true,⟨true, 58, (-2,-2)⟩,⟨true, 58, (-2,-2)⟩⟩ (1215,-58) (1215,-58) 12364 156 155 43716 38169 305 = true := by decide +kernel
theorem h166 : Goal 33 (-36) := valid ⟨true,⟨true, 58, (-2,-2)⟩,⟨true, 58, (-2,-2)⟩⟩ (1215,-58) (1215,-58) 33 (-36) 12364 156 155 43716 38169 305 (by decide +kernel) t166
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t167 : trial ⟨true,⟨true, 275, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-275) (-1215,22) 11324 145 144 41519 38672 318 = true := by decide +kernel
theorem h167 : Goal 33 (-20) := valid ⟨true,⟨true, 275, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-275) (-1215,22) 33 (-20) 11324 145 144 41519 38672 318 (by decide +kernel) t167
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t168 : trial ⟨true,⟨true, 271, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-271) (-1215,22) 11336 141 140 39811 37604 314 = true := by decide +kernel
theorem h168 : Goal 33 (-16) := valid ⟨true,⟨true, 271, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-271) (-1215,22) 33 (-16) 11336 141 140 39811 37604 314 (by decide +kernel) t168
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t169 : trial ⟨false,⟨true, 260, (-2,-2)⟩,⟨false, 66, (2,2)⟩⟩ (-260,1215) (66,-1215) 12252 147 146 39493 44297 342 = true := by decide +kernel
theorem h169 : Goal 33 (-14) := valid ⟨false,⟨true, 260, (-2,-2)⟩,⟨false, 66, (2,2)⟩⟩ (-260,1215) (66,-1215) 33 (-14) 12252 147 146 39493 44297 342 (by decide +kernel) t169
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t170 : trial ⟨false,⟨true, 262, (-2,-2)⟩,⟨false, 66, (2,2)⟩⟩ (-262,1215) (66,-1215) 12380 143 142 38846 43522 345 = true := by decide +kernel
theorem h170 : Goal 33 (-10) := valid ⟨false,⟨true, 262, (-2,-2)⟩,⟨false, 66, (2,2)⟩⟩ (-262,1215) (66,-1215) 33 (-10) 12380 143 142 38846 43522 345 (by decide +kernel) t170
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t171 : trial ⟨true,⟨true, 215, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-215) (-1215,22) 10444 123 122 27847 28124 258 = true := by decide +kernel
theorem h171 : Goal 33 (2) := valid ⟨true,⟨true, 215, (-2,-2)⟩,⟨false, 22, (2,2)⟩⟩ (1215,-215) (-1215,22) 33 (2) 10444 123 122 27847 28124 258 (by decide +kernel) t171
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t172 : trial ⟨true,⟨false, 541, (-2,2)⟩,⟨true, 21, (-2,-2)⟩⟩ (1215,541) (1215,-21) 19500 119 120 3597 5070 581 = true := by decide +kernel
theorem h172 : Goal 33 (12) := valid ⟨true,⟨false, 541, (-2,2)⟩,⟨true, 21, (-2,-2)⟩⟩ (1215,541) (1215,-21) 33 (12) 19500 119 120 3597 5070 581 (by decide +kernel) t172
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t173 : trial ⟨true,⟨false, 44, (-2,2)⟩,⟨true, 111, (-2,-2)⟩⟩ (1215,44) (1215,-111) 12512 136 136 16656 18593 174 = true := by decide +kernel
theorem h173 : Goal 33 (14) := valid ⟨true,⟨false, 44, (-2,2)⟩,⟨true, 111, (-2,-2)⟩⟩ (1215,44) (1215,-111) 33 (14) 12512 136 136 16656 18593 174 (by decide +kernel) t173
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t174 : trial ⟨false,⟨false, 253, (2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (253,1215) (-23,1215) 14324 191 192 5828 12186 294 = true := by decide +kernel
theorem h174 : Goal 33 (22) := valid ⟨false,⟨false, 253, (2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (253,1215) (-23,1215) 33 (22) 14324 191 192 5828 12186 294 (by decide +kernel) t174
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t175 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6080 111 111 7079 10920 130 = true := by decide +kernel
theorem h175 : Goal 35 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 35 (-44) 6080 111 111 7079 10920 130 (by decide +kernel) t175
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t176 : trial ⟨true,⟨true, 60, (-2,-2)⟩,⟨true, 60, (-2,-2)⟩⟩ (1215,-60) (1215,-60) 7884 160 159 16036 10029 125 = true := by decide +kernel
theorem h176 : Goal 35 (-38) := valid ⟨true,⟨true, 60, (-2,-2)⟩,⟨true, 60, (-2,-2)⟩⟩ (1215,-60) (1215,-60) 35 (-38) 7884 160 159 16036 10029 125 (by decide +kernel) t176
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t177 : trial ⟨true,⟨false, 146, (2,2)⟩,⟨true, 75, (-2,-2)⟩⟩ (-1215,146) (1215,-75) 22816 342 342 28873 16596 240 = true := by decide +kernel
theorem h177 : Goal 35 (-36) := valid ⟨true,⟨false, 146, (2,2)⟩,⟨true, 75, (-2,-2)⟩⟩ (-1215,146) (1215,-75) 35 (-36) 22816 342 342 28873 16596 240 (by decide +kernel) t177
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t178 : trial ⟨true,⟨true, 50, (-2,-2)⟩,⟨true, 50, (-2,-2)⟩⟩ (1215,-50) (1215,-50) 7772 150 149 12936 8799 111 = true := by decide +kernel
theorem h178 : Goal 35 (-28) := valid ⟨true,⟨true, 50, (-2,-2)⟩,⟨true, 50, (-2,-2)⟩⟩ (1215,-50) (1215,-50) 35 (-28) 7772 150 149 12936 8799 111 (by decide +kernel) t178
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t179 : trial ⟨false,⟨false, 44, (2,-2)⟩,⟨true, 328, (-2,-2)⟩⟩ (44,1215) (-328,1215) 14284 141 140 47329 52231 399 = true := by decide +kernel
theorem h179 : Goal 35 (2) := valid ⟨false,⟨false, 44, (2,-2)⟩,⟨true, 328, (-2,-2)⟩⟩ (44,1215) (-328,1215) 35 (2) 14284 141 140 47329 52231 399 (by decide +kernel) t179
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t180 : trial ⟨false,⟨false, 61, (2,-2)⟩,⟨true, 70, (-2,-2)⟩⟩ (61,1215) (-70,1215) 13912 119 119 9474 13647 151 = true := by decide +kernel
theorem h180 : Goal 35 (8) := valid ⟨false,⟨false, 61, (2,-2)⟩,⟨true, 70, (-2,-2)⟩⟩ (61,1215) (-70,1215) 35 (8) 13912 119 119 9474 13647 151 (by decide +kernel) t180
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t181 : trial ⟨true,⟨false, 190, (2,2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,190) (-1215,-26) 11212 110 109 3679 5676 234 = true := by decide +kernel
theorem h181 : Goal 35 (18) := valid ⟨true,⟨false, 190, (2,2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,190) (-1215,-26) 35 (18) 11212 110 109 3679 5676 234 (by decide +kernel) t181
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t182 : trial ⟨true,⟨true, 18, (-2,-2)⟩,⟨true, 18, (-2,-2)⟩⟩ (1215,-18) (1215,-18) 12332 100 99 28236 30449 342 = true := by decide +kernel
theorem h182 : Goal 35 (22) := valid ⟨true,⟨true, 18, (-2,-2)⟩,⟨true, 18, (-2,-2)⟩⟩ (1215,-18) (1215,-18) 35 (22) 12332 100 99 28236 30449 342 (by decide +kernel) t182
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t183 : trial ⟨true,⟨true, 40, (2,-2)⟩,⟨true, 40, (2,-2)⟩⟩ (-1215,-40) (-1215,-40) 10380 110 109 5888 9629 112 = true := by decide +kernel
theorem h183 : Goal 35 (34) := valid ⟨true,⟨true, 40, (2,-2)⟩,⟨true, 40, (2,-2)⟩⟩ (-1215,-40) (-1215,-40) 35 (34) 10380 110 109 5888 9629 112 (by decide +kernel) t183
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t184 : trial ⟨true,⟨true, 137, (-2,-2)⟩,⟨false, 80, (-2,2)⟩⟩ (1215,-137) (1215,80) 13900 124 123 18425 23134 236 = true := by decide +kernel
theorem h184 : Goal 35 (38) := valid ⟨true,⟨true, 137, (-2,-2)⟩,⟨false, 80, (-2,2)⟩⟩ (1215,-137) (1215,80) 35 (38) 13900 124 123 18425 23134 236 (by decide +kernel) t184
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t185 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6132 113 113 7433 11570 134 = true := by decide +kernel
theorem h185 : Goal 37 (-44) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 37 (-44) 6132 113 113 7433 11570 134 (by decide +kernel) t185
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t186 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6132 111 111 7301 11366 134 = true := by decide +kernel
theorem h186 : Goal 37 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 37 (-42) 6132 111 111 7301 11366 134 (by decide +kernel) t186
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t187 : trial ⟨true,⟨true, 62, (-2,-2)⟩,⟨true, 62, (-2,-2)⟩⟩ (1215,-62) (1215,-62) 6860 162 162 12081 5638 99 = true := by decide +kernel
theorem h187 : Goal 37 (-40) := valid ⟨true,⟨true, 62, (-2,-2)⟩,⟨true, 62, (-2,-2)⟩⟩ (1215,-62) (1215,-62) 37 (-40) 6860 162 162 12081 5638 99 (by decide +kernel) t187
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t188 : trial ⟨true,⟨true, 58, (-2,-2)⟩,⟨true, 58, (-2,-2)⟩⟩ (1215,-58) (1215,-58) 7724 160 159 15396 9709 121 = true := by decide +kernel
theorem h188 : Goal 37 (-36) := valid ⟨true,⟨true, 58, (-2,-2)⟩,⟨true, 58, (-2,-2)⟩⟩ (1215,-58) (1215,-58) 37 (-36) 7724 160 159 15396 9709 121 (by decide +kernel) t188
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t189 : trial ⟨true,⟨true, 46, (-2,-2)⟩,⟨false, 100, (2,2)⟩⟩ (1215,-46) (-1215,100) 10120 139 139 7801 3946 168 = true := by decide +kernel
theorem h189 : Goal 37 (-28) := valid ⟨true,⟨true, 46, (-2,-2)⟩,⟨false, 100, (2,2)⟩⟩ (1215,-46) (-1215,100) 37 (-28) 10120 139 139 7801 3946 168 (by decide +kernel) t189
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t190 : trial ⟨true,⟨true, 28, (-2,-2)⟩,⟨true, 28, (-2,-2)⟩⟩ (1215,-28) (1215,-28) 5824 128 128 5691 4960 69 = true := by decide +kernel
theorem h190 : Goal 37 (-6) := valid ⟨true,⟨true, 28, (-2,-2)⟩,⟨true, 28, (-2,-2)⟩⟩ (1215,-28) (1215,-28) 37 (-6) 5824 128 128 5691 4960 69 (by decide +kernel) t190
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t191 : trial ⟨false,⟨true, 215, (-2,2)⟩,⟨true, 215, (-2,2)⟩⟩ (-215,-1215) (-215,-1215) 15700 419 419 162350 177849 463 = true := by decide +kernel
theorem h191 : Goal 37 (-4) := valid ⟨false,⟨true, 215, (-2,2)⟩,⟨true, 215, (-2,2)⟩⟩ (-215,-1215) (-215,-1215) 37 (-4) 15700 419 419 162350 177849 463 (by decide +kernel) t191
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t192 : trial ⟨false,⟨false, 44, (2,-2)⟩,⟨true, 181, (-2,2)⟩⟩ (44,1215) (-181,-1215) 10720 102 103 19607 23422 258 = true := by decide +kernel
theorem h192 : Goal 37 (4) := valid ⟨false,⟨false, 44, (2,-2)⟩,⟨true, 181, (-2,2)⟩⟩ (44,1215) (-181,-1215) 37 (4) 10720 102 103 19607 23422 258 (by decide +kernel) t192
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t193 : trial ⟨true,⟨false, 51, (2,2)⟩,⟨false, 51, (2,2)⟩⟩ (-1215,51) (-1215,51) 12284 96 96 2130 3319 84 = true := by decide +kernel
theorem h193 : Goal 37 (12) := valid ⟨true,⟨false, 51, (2,2)⟩,⟨false, 51, (2,2)⟩⟩ (-1215,51) (-1215,51) 37 (12) 12284 96 96 2130 3319 84 (by decide +kernel) t193
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t194 : trial ⟨true,⟨true, 20, (-2,-2)⟩,⟨false, 129, (-2,2)⟩⟩ (1215,-20) (1215,129) 9388 119 120 3596 5793 169 = true := by decide +kernel
theorem h194 : Goal 37 (18) := valid ⟨true,⟨true, 20, (-2,-2)⟩,⟨false, 129, (-2,2)⟩⟩ (1215,-20) (1215,129) 37 (18) 9388 119 120 3596 5793 169 (by decide +kernel) t194
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t195 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6184 113 113 7659 12024 138 = true := by decide +kernel
theorem h195 : Goal 39 (-42) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 39 (-42) 6184 113 113 7659 12024 138 (by decide +kernel) t195
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t196 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6184 111 111 7523 11812 138 = true := by decide +kernel
theorem h196 : Goal 39 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 39 (-40) 6184 111 111 7523 11812 138 (by decide +kernel) t196
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t197 : trial ⟨true,⟨true, 65, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-65) (-1215,21) 6944 164 163 12336 6181 106 = true := by decide +kernel
theorem h197 : Goal 39 (-38) := valid ⟨true,⟨true, 65, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-65) (-1215,21) 39 (-38) 6944 164 163 12336 6181 106 (by decide +kernel) t197
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t198 : trial ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 8012 156 155 16260 11649 129 = true := by decide +kernel
theorem h198 : Goal 39 (-30) := valid ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 39 (-30) 8012 156 155 16260 11649 129 (by decide +kernel) t198
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t199 : trial ⟨true,⟨true, 23, (-2,-2)⟩,⟨false, 185, (-2,2)⟩⟩ (1215,-23) (1215,185) 12996 158 159 5137 5176 227 = true := by decide +kernel
theorem h199 : Goal 39 (0) := valid ⟨true,⟨true, 23, (-2,-2)⟩,⟨false, 185, (-2,2)⟩⟩ (1215,-23) (1215,185) 39 (0) 12996 158 159 5137 5176 227 (by decide +kernel) t199
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t200 : trial ⟨true,⟨false, 83, (2,2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,83) (-1215,-26) 8276 112 111 3837 4320 128 = true := by decide +kernel
theorem h200 : Goal 39 (4) := valid ⟨true,⟨false, 83, (2,2)⟩,⟨true, 26, (2,-2)⟩⟩ (-1215,83) (-1215,-26) 39 (4) 8276 112 111 3837 4320 128 (by decide +kernel) t200
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t201 : trial ⟨true,⟨true, 24, (-2,-2)⟩,⟨true, 24, (-2,-2)⟩⟩ (1215,-24) (1215,-24) 14332 110 109 39636 41419 419 = true := by decide +kernel
theorem h201 : Goal 39 (16) := valid ⟨true,⟨true, 24, (-2,-2)⟩,⟨true, 24, (-2,-2)⟩⟩ (1215,-24) (1215,-24) 39 (16) 14332 110 109 39636 41419 419 (by decide +kernel) t201
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t202 : trial ⟨true,⟨true, 111, (-2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (1215,-111) (1215,44) 8132 117 116 14085 16212 173 = true := by decide +kernel
theorem h202 : Goal 39 (18) := valid ⟨true,⟨true, 111, (-2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (1215,-111) (1215,44) 39 (18) 8132 117 116 14085 16212 173 (by decide +kernel) t202
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t203 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6236 113 113 7885 12478 142 = true := by decide +kernel
theorem h203 : Goal 41 (-40) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 41 (-40) 6236 113 113 7885 12478 142 (by decide +kernel) t203
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t204 : trial ⟨true,⟨true, 61, (-2,-2)⟩,⟨false, 84, (2,2)⟩⟩ (1215,-61) (-1215,84) 8596 168 168 11802 5459 164 = true := by decide +kernel
theorem h204 : Goal 41 (-38) := valid ⟨true,⟨true, 61, (-2,-2)⟩,⟨false, 84, (2,2)⟩⟩ (1215,-61) (-1215,84) 41 (-38) 8596 168 168 11802 5459 164 (by decide +kernel) t204
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t205 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6312 109 109 8041 12474 146 = true := by decide +kernel
theorem h205 : Goal 41 (-36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 41 (-36) 6312 109 109 8041 12474 146 (by decide +kernel) t205
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t206 : trial ⟨true,⟨false, 707, (2,2)⟩,⟨true, 49, (2,-2)⟩⟩ (-1215,707) (-1215,-49) 26364 167 166 9401 5126 774 = true := by decide +kernel
theorem h206 : Goal 41 (-26) := valid ⟨true,⟨false, 707, (2,2)⟩,⟨true, 49, (2,-2)⟩⟩ (-1215,707) (-1215,-49) 41 (-26) 26364 167 166 9401 5126 774 (by decide +kernel) t206
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t207 : trial ⟨true,⟨true, 40, (-2,-2)⟩,⟨true, 40, (-2,-2)⟩⟩ (1215,-40) (1215,-40) 6480 144 144 13607 11056 119 = true := by decide +kernel
theorem h207 : Goal 41 (-18) := valid ⟨true,⟨true, 40, (-2,-2)⟩,⟨true, 40, (-2,-2)⟩⟩ (1215,-40) (1215,-40) 41 (-18) 6480 144 144 13607 11056 119 (by decide +kernel) t207
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t208 : trial ⟨true,⟨false, 35, (-2,2)⟩,⟨true, 131, (-2,-2)⟩⟩ (1215,35) (1215,-131) 10588 136 135 19086 19397 183 = true := by decide +kernel
theorem h208 : Goal 41 (2) := valid ⟨true,⟨false, 35, (-2,2)⟩,⟨true, 131, (-2,-2)⟩⟩ (1215,35) (1215,-131) 41 (2) 10588 136 135 19086 19397 183 (by decide +kernel) t208
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t209 : trial ⟨true,⟨true, 95, (-2,-2)⟩,⟨false, 56, (-2,2)⟩⟩ (1215,-95) (1215,56) 7740 121 120 12869 14590 170 = true := by decide +kernel
theorem h209 : Goal 41 (14) := valid ⟨true,⟨true, 95, (-2,-2)⟩,⟨false, 56, (-2,2)⟩⟩ (1215,-95) (1215,56) 41 (14) 7740 121 120 12869 14590 170 (by decide +kernel) t209
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t210 : trial ⟨true,⟨true, 169, (-2,-2)⟩,⟨false, 58, (-2,2)⟩⟩ (1215,-169) (1215,58) 9660 121 120 21825 23786 246 = true := by decide +kernel
theorem h210 : Goal 41 (16) := valid ⟨true,⟨true, 169, (-2,-2)⟩,⟨false, 58, (-2,2)⟩⟩ (1215,-169) (1215,58) 41 (16) 9660 121 120 21825 23786 246 (by decide +kernel) t210
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t211 : trial ⟨true,⟨true, 179, (-2,-2)⟩,⟨false, 60, (-2,2)⟩⟩ (1215,-179) (1215,60) 9920 121 120 23037 25238 258 = true := by decide +kernel
theorem h211 : Goal 41 (18) := valid ⟨true,⟨true, 179, (-2,-2)⟩,⟨false, 60, (-2,2)⟩⟩ (1215,-179) (1215,60) 41 (18) 9920 121 120 23037 25238 258 (by decide +kernel) t211
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t212 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6408 113 113 8789 13610 152 = true := by decide +kernel
theorem h212 : Goal 43 (-38) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 43 (-38) 6408 113 113 8789 13610 152 (by decide +kernel) t212
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t213 : trial ⟨true,⟨true, 55, (-2,-2)⟩,⟨true, 55, (-2,-2)⟩⟩ (1215,-55) (1215,-55) 6668 162 162 12723 7582 103 = true := by decide +kernel
theorem h213 : Goal 43 (-32) := valid ⟨true,⟨true, 55, (-2,-2)⟩,⟨true, 55, (-2,-2)⟩⟩ (1215,-55) (1215,-55) 43 (-32) 6668 162 162 12723 7582 103 (by decide +kernel) t213
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t214 : trial ⟨true,⟨true, 97, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-97) (-1215,21) 7788 154 153 16668 13039 139 = true := by decide +kernel
theorem h214 : Goal 43 (-24) := valid ⟨true,⟨true, 97, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-97) (-1215,21) 43 (-24) 7788 154 153 16668 13039 139 (by decide +kernel) t214
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t215 : trial ⟨true,⟨true, 39, (-2,-2)⟩,⟨false, 69, (-2,2)⟩⟩ (1215,-39) (1215,69) 6648 146 146 7079 4786 127 = true := by decide +kernel
theorem h215 : Goal 43 (-16) := valid ⟨true,⟨true, 39, (-2,-2)⟩,⟨false, 69, (-2,2)⟩⟩ (1215,-39) (1215,69) 43 (-16) 6648 146 146 7079 4786 127 (by decide +kernel) t215
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t216 : trial ⟨true,⟨true, 30, (2,-2)⟩,⟨false, 167, (-2,2)⟩⟩ (-1215,-30) (1215,167) 12060 146 147 5473 4634 212 = true := by decide +kernel
theorem h216 : Goal 43 (-6) := valid ⟨true,⟨true, 30, (2,-2)⟩,⟨false, 167, (-2,2)⟩⟩ (-1215,-30) (1215,167) 43 (-6) 12060 146 147 5473 4634 212 (by decide +kernel) t216
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t217 : trial ⟨true,⟨true, 27, (-2,-2)⟩,⟨true, 27, (-2,-2)⟩⟩ (1215,-27) (1215,-27) 9740 132 131 24060 23841 211 = true := by decide +kernel
theorem h217 : Goal 43 (-2) := valid ⟨true,⟨true, 27, (-2,-2)⟩,⟨true, 27, (-2,-2)⟩⟩ (1215,-27) (1215,-27) 43 (-2) 9740 132 131 24060 23841 211 (by decide +kernel) t217
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t218 : trial ⟨true,⟨true, 23, (-2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (1215,-23) (1215,-23) 7212 130 129 11216 11259 111 = true := by decide +kernel
theorem h218 : Goal 43 (0) := valid ⟨true,⟨true, 23, (-2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (1215,-23) (1215,-23) 43 (0) 7212 130 129 11216 11259 111 (by decide +kernel) t218
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t219 : trial ⟨true,⟨true, 80, (2,-2)⟩,⟨false, 100, (-2,2)⟩⟩ (-1215,-80) (1215,100) 11372 174 174 15237 17716 197 = true := by decide +kernel
theorem h219 : Goal 43 (14) := valid ⟨true,⟨true, 80, (2,-2)⟩,⟨false, 100, (-2,2)⟩⟩ (-1215,-80) (1215,100) 43 (14) 11372 174 174 15237 17716 197 (by decide +kernel) t219
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t220 : trial ⟨false,⟨true, 370, (-2,-2)⟩,⟨false, 80, (2,-2)⟩⟩ (-370,1215) (80,1215) 14272 204 203 77483 86230 470 = true := by decide +kernel
theorem h220 : Goal 43 (18) := valid ⟨false,⟨true, 370, (-2,-2)⟩,⟨false, 80, (2,-2)⟩⟩ (-370,1215) (80,1215) 43 (18) 14272 204 203 77483 86230 470 (by decide +kernel) t220
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t221 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6340 113 113 8337 13386 150 = true := by decide +kernel
theorem h221 : Goal 45 (-36) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 45 (-36) 6340 113 113 8337 13386 150 (by decide +kernel) t221
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t222 : trial ⟨true,⟨true, 56, (-2,-2)⟩,⟨true, 56, (-2,-2)⟩⟩ (1215,-56) (1215,-56) 9260 166 165 27260 21695 189 = true := by decide +kernel
theorem h222 : Goal 45 (-34) := valid ⟨true,⟨true, 56, (-2,-2)⟩,⟨true, 56, (-2,-2)⟩⟩ (1215,-56) (1215,-56) 45 (-34) 9260 166 165 27260 21695 189 (by decide +kernel) t222
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t223 : trial ⟨true,⟨true, 69, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-69) (-1215,21) 7060 164 163 13156 7985 111 = true := by decide +kernel
theorem h223 : Goal 45 (-32) := valid ⟨true,⟨true, 69, (-2,-2)⟩,⟨false, 21, (2,2)⟩⟩ (1215,-69) (-1215,21) 45 (-32) 7060 164 163 13156 7985 111 (by decide +kernel) t223
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t224 : trial ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 7452 162 161 15264 10479 119 = true := by decide +kernel
theorem h224 : Goal 45 (-30) := valid ⟨true,⟨true, 52, (-2,-2)⟩,⟨true, 52, (-2,-2)⟩⟩ (1215,-52) (1215,-52) 45 (-30) 7452 162 161 15264 10479 119 (by decide +kernel) t224
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t225 : trial ⟨true,⟨true, 46, (-2,-2)⟩,⟨true, 46, (-2,-2)⟩⟩ (1215,-46) (1215,-46) 9964 156 155 29988 26313 217 = true := by decide +kernel
theorem h225 : Goal 45 (-24) := valid ⟨true,⟨true, 46, (-2,-2)⟩,⟨true, 46, (-2,-2)⟩⟩ (1215,-46) (1215,-46) 45 (-24) 9964 156 155 29988 26313 217 (by decide +kernel) t225
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t226 : trial ⟨true,⟨true, 40, (-2,-2)⟩,⟨true, 40, (-2,-2)⟩⟩ (1215,-40) (1215,-40) 10908 150 149 34236 31599 255 = true := by decide +kernel
theorem h226 : Goal 45 (-18) := valid ⟨true,⟨true, 40, (-2,-2)⟩,⟨true, 40, (-2,-2)⟩⟩ (1215,-40) (1215,-40) 45 (-18) 10908 150 149 34236 31599 255 (by decide +kernel) t226
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t227 : trial ⟨true,⟨true, 23, (-2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (1215,-23) (1215,-23) 7408 130 129 11996 12299 119 = true := by decide +kernel
theorem h227 : Goal 45 (2) := valid ⟨true,⟨true, 23, (-2,-2)⟩,⟨true, 23, (-2,-2)⟩⟩ (1215,-23) (1215,-23) 45 (2) 7408 130 129 11996 12299 119 (by decide +kernel) t227
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t228 : trial ⟨true,⟨true, 133, (-2,-2)⟩,⟨false, 48, (-2,2)⟩⟩ (1215,-133) (1215,48) 8716 126 125 18180 18975 200 = true := by decide +kernel
theorem h228 : Goal 45 (6) := valid ⟨true,⟨true, 133, (-2,-2)⟩,⟨false, 48, (-2,2)⟩⟩ (1215,-133) (1215,48) 45 (6) 8716 126 125 18180 18975 200 (by decide +kernel) t228
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t229 : trial ⟨true,⟨true, 95, (-2,-2)⟩,⟨false, 50, (-2,2)⟩⟩ (1215,-95) (1215,50) 7740 124 123 13180 14209 164 = true := by decide +kernel
theorem h229 : Goal 45 (8) := valid ⟨true,⟨true, 95, (-2,-2)⟩,⟨false, 50, (-2,2)⟩⟩ (1215,-95) (1215,50) 45 (8) 7740 124 123 13180 14209 164 (by decide +kernel) t229
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t230 : trial ⟨true,⟨true, 235, (-2,-2)⟩,⟨false, 52, (-2,2)⟩⟩ (1215,-235) (1215,52) 11372 122 121 30048 31303 306 = true := by decide +kernel
theorem h230 : Goal 45 (10) := valid ⟨true,⟨true, 235, (-2,-2)⟩,⟨false, 52, (-2,2)⟩⟩ (1215,-235) (1215,52) 45 (10) 11372 122 121 30048 31303 306 (by decide +kernel) t230
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t231 : trial ⟨true,⟨true, 102, (-2,-2)⟩,⟨false, 42, (-2,2)⟩⟩ (1215,-102) (1215,42) 7912 143 142 16081 18682 162 = true := by decide +kernel
theorem h231 : Goal 45 (18) := valid ⟨true,⟨true, 102, (-2,-2)⟩,⟨false, 42, (-2,2)⟩⟩ (1215,-102) (1215,42) 45 (18) 7912 143 142 16081 18682 162 (by decide +kernel) t231
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t232 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6392 113 113 8563 13840 154 = true := by decide +kernel
theorem h232 : Goal 47 (-34) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 47 (-34) 6392 113 113 8563 13840 154 (by decide +kernel) t232
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t233 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6416 111 111 8633 13818 156 = true := by decide +kernel
theorem h233 : Goal 47 (-32) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 47 (-32) 6416 111 111 8633 13818 156 (by decide +kernel) t233
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t234 : trial ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 6392 109 109 8259 13352 154 = true := by decide +kernel
theorem h234 : Goal 47 (-30) := valid ⟨false,⟨true, 21, (-2,-2)⟩,⟨true, 21, (-2,-2)⟩⟩ (-21,1215) (-21,1215) 47 (-30) 6392 109 109 8259 13352 154 (by decide +kernel) t234
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t235 : trial ⟨true,⟨true, 48, (-2,-2)⟩,⟨true, 48, (-2,-2)⟩⟩ (1215,-48) (1215,-48) 7572 160 159 16036 11949 125 = true := by decide +kernel
theorem h235 : Goal 47 (-26) := valid ⟨true,⟨true, 48, (-2,-2)⟩,⟨true, 48, (-2,-2)⟩⟩ (1215,-48) (1215,-48) 47 (-26) 7572 160 159 16036 11949 125 (by decide +kernel) t235
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t236 : trial ⟨true,⟨true, 46, (-2,-2)⟩,⟨true, 46, (-2,-2)⟩⟩ (1215,-46) (1215,-46) 7516 158 157 15362 11641 122 = true := by decide +kernel
theorem h236 : Goal 47 (-24) := valid ⟨true,⟨true, 46, (-2,-2)⟩,⟨true, 46, (-2,-2)⟩⟩ (1215,-46) (1215,-46) 47 (-24) 7516 158 157 15362 11641 122 (by decide +kernel) t236
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t237 : trial ⟨false,⟨true, 168, (-2,-2)⟩,⟨false, 84, (2,-2)⟩⟩ (-168,1215) (84,1215) 8996 179 179 31479 39870 269 = true := by decide +kernel
theorem h237 : Goal 47 (-22) := valid ⟨false,⟨true, 168, (-2,-2)⟩,⟨false, 84, (2,-2)⟩⟩ (-168,1215) (84,1215) 47 (-22) 8996 179 179 31479 39870 269 (by decide +kernel) t237
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t238 : trial ⟨true,⟨true, 48, (-2,-2)⟩,⟨true, 48, (-2,-2)⟩⟩ (1215,-48) (1215,-48) 11564 154 153 38844 35831 277 = true := by decide +kernel
theorem h238 : Goal 47 (-20) := valid ⟨true,⟨true, 48, (-2,-2)⟩,⟨true, 48, (-2,-2)⟩⟩ (1215,-48) (1215,-48) 47 (-20) 11564 154 153 38844 35831 277 (by decide +kernel) t238
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t239 : trial ⟨true,⟨true, 39, (-2,-2)⟩,⟨false, 39, (-2,2)⟩⟩ (1215,-39) (1215,39) 6252 150 150 7271 4918 97 = true := by decide +kernel
theorem h239 : Goal 47 (-16) := valid ⟨true,⟨true, 39, (-2,-2)⟩,⟨false, 39, (-2,2)⟩⟩ (1215,-39) (1215,39) 47 (-16) 6252 150 150 7271 4918 97 (by decide +kernel) t239
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t240 : trial ⟨true,⟨true, 34, (-2,-2)⟩,⟨true, 34, (-2,-2)⟩⟩ (1215,-34) (1215,-34) 9036 146 145 22812 21119 183 = true := by decide +kernel
theorem h240 : Goal 47 (-12) := valid ⟨true,⟨true, 34, (-2,-2)⟩,⟨true, 34, (-2,-2)⟩⟩ (1215,-34) (1215,-34) 47 (-12) 9036 146 145 22812 21119 183 (by decide +kernel) t240
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t241 : trial ⟨true,⟨true, 18, (-2,-2)⟩,⟨true, 18, (-2,-2)⟩⟩ (1215,-18) (1215,-18) 11548 130 129 32796 33359 296 = true := by decide +kernel
theorem h241 : Goal 47 (4) := valid ⟨true,⟨true, 18, (-2,-2)⟩,⟨true, 18, (-2,-2)⟩⟩ (1215,-18) (1215,-18) 47 (4) 11548 130 129 32796 33359 296 (by decide +kernel) t241
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t242 : trial ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 13404 126 125 40860 41907 372 = true := by decide +kernel
theorem h242 : Goal 47 (8) := valid ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 47 (8) 13404 126 125 40860 41907 372 (by decide +kernel) t242
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t243 : trial ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 15596 122 121 49812 51311 460 = true := by decide +kernel
theorem h243 : Goal 47 (12) := valid ⟨true,⟨true, 22, (-2,-2)⟩,⟨true, 22, (-2,-2)⟩⟩ (1215,-22) (1215,-22) 47 (12) 15596 122 121 49812 51311 460 (by decide +kernel) t243
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t244 : trial ⟨true,⟨true, 106, (-2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (1215,-106) (1215,44) 8016 147 146 17121 20088 168 = true := by decide +kernel
theorem h244 : Goal 47 (20) := valid ⟨true,⟨true, 106, (-2,-2)⟩,⟨false, 44, (-2,2)⟩⟩ (1215,-106) (1215,44) 47 (20) 8016 147 146 17121 20088 168 (by decide +kernel) t244
end MovingAnt

namespace MovingAnt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem t245 : trial ⟨false,⟨true, 416, (-2,-2)⟩,⟨false, 87, (2,2)⟩⟩ (-416,1215) (87,-1215) 15480 112 111 47675 52914 520 = true := by decide +kernel
theorem h245 : Goal 47 (22) := valid ⟨false,⟨true, 416, (-2,-2)⟩,⟨false, 87, (2,2)⟩⟩ (-416,1215) (87,-1215) 47 (22) 15480 112 111 47675 52914 520 (by decide +kernel) t245
end MovingAnt

namespace MovingAnt

private theorem coverEnum24 (P : Nat → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5)
    (p6 : P 6) (p7 : P 7) (p8 : P 8) (p9 : P 9) (p10 : P 10) (p11 : P 11)
    (p12 : P 12) (p13 : P 13) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p17 : P 17)
    (p18 : P 18) (p19 : P 19) (p20 : P 20) (p21 : P 21) (p22 : P 22) (p23 : P 23)
    : ∀ k : Nat, k < 24 → P k := by
  intro k
  cases k
  · exact fun _ => p0
  rename_i k
  cases k
  · exact fun _ => p1
  rename_i k
  cases k
  · exact fun _ => p2
  rename_i k
  cases k
  · exact fun _ => p3
  rename_i k
  cases k
  · exact fun _ => p4
  rename_i k
  cases k
  · exact fun _ => p5
  rename_i k
  cases k
  · exact fun _ => p6
  rename_i k
  cases k
  · exact fun _ => p7
  rename_i k
  cases k
  · exact fun _ => p8
  rename_i k
  cases k
  · exact fun _ => p9
  rename_i k
  cases k
  · exact fun _ => p10
  rename_i k
  cases k
  · exact fun _ => p11
  rename_i k
  cases k
  · exact fun _ => p12
  rename_i k
  cases k
  · exact fun _ => p13
  rename_i k
  cases k
  · exact fun _ => p14
  rename_i k
  cases k
  · exact fun _ => p15
  rename_i k
  cases k
  · exact fun _ => p16
  rename_i k
  cases k
  · exact fun _ => p17
  rename_i k
  cases k
  · exact fun _ => p18
  rename_i k
  cases k
  · exact fun _ => p19
  rename_i k
  cases k
  · exact fun _ => p20
  rename_i k
  cases k
  · exact fun _ => p21
  rename_i k
  cases k
  · exact fun _ => p22
  rename_i k
  cases k
  · exact fun _ => p23
  rename_i k
  omega


private theorem coverEnum45 (P : Nat → Prop)
    (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) (p4 : P 4) (p5 : P 5)
    (p6 : P 6) (p7 : P 7) (p8 : P 8) (p9 : P 9) (p10 : P 10) (p11 : P 11)
    (p12 : P 12) (p13 : P 13) (p14 : P 14) (p15 : P 15) (p16 : P 16) (p17 : P 17)
    (p18 : P 18) (p19 : P 19) (p20 : P 20) (p21 : P 21) (p22 : P 22) (p23 : P 23)
    (p24 : P 24) (p25 : P 25) (p26 : P 26) (p27 : P 27) (p28 : P 28) (p29 : P 29)
    (p30 : P 30) (p31 : P 31) (p32 : P 32) (p33 : P 33) (p34 : P 34) (p35 : P 35)
    (p36 : P 36) (p37 : P 37) (p38 : P 38) (p39 : P 39) (p40 : P 40) (p41 : P 41)
    (p42 : P 42) (p43 : P 43) (p44 : P 44)
    : ∀ k : Nat, k < 45 → P k := by
  intro k
  cases k
  · exact fun _ => p0
  rename_i k
  cases k
  · exact fun _ => p1
  rename_i k
  cases k
  · exact fun _ => p2
  rename_i k
  cases k
  · exact fun _ => p3
  rename_i k
  cases k
  · exact fun _ => p4
  rename_i k
  cases k
  · exact fun _ => p5
  rename_i k
  cases k
  · exact fun _ => p6
  rename_i k
  cases k
  · exact fun _ => p7
  rename_i k
  cases k
  · exact fun _ => p8
  rename_i k
  cases k
  · exact fun _ => p9
  rename_i k
  cases k
  · exact fun _ => p10
  rename_i k
  cases k
  · exact fun _ => p11
  rename_i k
  cases k
  · exact fun _ => p12
  rename_i k
  cases k
  · exact fun _ => p13
  rename_i k
  cases k
  · exact fun _ => p14
  rename_i k
  cases k
  · exact fun _ => p15
  rename_i k
  cases k
  · exact fun _ => p16
  rename_i k
  cases k
  · exact fun _ => p17
  rename_i k
  cases k
  · exact fun _ => p18
  rename_i k
  cases k
  · exact fun _ => p19
  rename_i k
  cases k
  · exact fun _ => p20
  rename_i k
  cases k
  · exact fun _ => p21
  rename_i k
  cases k
  · exact fun _ => p22
  rename_i k
  cases k
  · exact fun _ => p23
  rename_i k
  cases k
  · exact fun _ => p24
  rename_i k
  cases k
  · exact fun _ => p25
  rename_i k
  cases k
  · exact fun _ => p26
  rename_i k
  cases k
  · exact fun _ => p27
  rename_i k
  cases k
  · exact fun _ => p28
  rename_i k
  cases k
  · exact fun _ => p29
  rename_i k
  cases k
  · exact fun _ => p30
  rename_i k
  cases k
  · exact fun _ => p31
  rename_i k
  cases k
  · exact fun _ => p32
  rename_i k
  cases k
  · exact fun _ => p33
  rename_i k
  cases k
  · exact fun _ => p34
  rename_i k
  cases k
  · exact fun _ => p35
  rename_i k
  cases k
  · exact fun _ => p36
  rename_i k
  cases k
  · exact fun _ => p37
  rename_i k
  cases k
  · exact fun _ => p38
  rename_i k
  cases k
  · exact fun _ => p39
  rename_i k
  cases k
  · exact fun _ => p40
  rename_i k
  cases k
  · exact fun _ => p41
  rename_i k
  cases k
  · exact fun _ => p42
  rename_i k
  cases k
  · exact fun _ => p43
  rename_i k
  cases k
  · exact fun _ => p44
  rename_i k
  omega



private def coverX (i : Nat) : Int := 2 * (i : Int) + 1
private def coverY (j : Nat) : Int := 2 * (j : Int) - 44
private def coverGate (i j : Nat) : Bool :=
  decide (coverX i - coverY j ≤ 81 ∧
    (coverX i, coverY j) ≠ ((1,4) : Int × Int) ∧
    (0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107 : Nat).testBit (45 * i + j) = true)

private def coverCell (Goal : Int → Int → Prop) (i j : Nat) : Prop :=
  coverGate i j = true → Goal (coverX i) (coverY j)

private theorem coverExcluded {Goal : Int → Int → Prop} {i j : Nat}
    (h : coverGate i j = false) : coverCell Goal i j :=
  fun e => Bool.noConfusion (h.symm.trans e)

private theorem coverFromTable (Goal : Int → Int → Prop)
    (tab : ∀ i : Nat, i < 24 → ∀ j : Nat, j < 45 → coverCell Goal i j) :
    let mask : Nat := 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107
  ∀ x y : Int, 0 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → x.natAbs % 2 = 1 → y.natAbs % 2 = 0 → (x,y) ≠ ((1,4) : Int × Int) →
    mask.testBit (45 * (x.toNat / 2) + (y+44).toNat / 2) = true → Goal x y := by
  intro mask x y xpos xmax ymin ymax _ diff oddX evenY ne bit
  let i := x.toNat / 2
  let j := (y + 44).toNat / 2
  have ix : i < 24 := by unfold i; omega
  have jy : j < 45 := by unfold j; omega
  have ex : coverX i = x := by unfold coverX i; omega
  have ey : coverY j = y := by unfold coverY j; omega
  have gate : coverGate i j = true := by
    unfold coverGate
    apply decide_eq_true
    rw [ex, ey]
    exact ⟨diff, ne, bit⟩
  have got := tab i ix j jy gate
  rw [ex, ey] at got
  exact got


private theorem coverBand0 (Goal : Int → Int → Prop)
    (h0 : Goal 1 (-44)) (h1 : Goal 1 (-42)) (h2 : Goal 1 (-40)) (h3 : Goal 1 (-28))
    (h4 : Goal 1 18) (h5 : Goal 1 20) (h6 : Goal 1 32) (h7 : Goal 1 34)
    (h8 : Goal 1 38) (h9 : Goal 1 40) (h10 : Goal 1 42) (h11 : Goal 1 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 0 j :=
  coverEnum45 (coverCell Goal 0)
    (fun _ => h0) (fun _ => h1) (fun _ => h2) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h3) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h4)
    (fun _ => h5) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h6) (fun _ => h7)
    (coverExcluded (by decide +kernel)) (fun _ => h8) (fun _ => h9) (fun _ => h10)
    (fun _ => h11)

private theorem coverBand1 (Goal : Int → Int → Prop)
    (h12 : Goal 3 (-44)) (h13 : Goal 3 (-42)) (h14 : Goal 3 (-40)) (h15 : Goal 3 (-38))
    (h16 : Goal 3 20) (h17 : Goal 3 36) (h18 : Goal 3 38) (h19 : Goal 3 40)
    (h20 : Goal 3 42) (h21 : Goal 3 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 1 j :=
  coverEnum45 (coverCell Goal 1)
    (fun _ => h12) (fun _ => h13) (fun _ => h14) (fun _ => h15)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h16) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h17) (fun _ => h18) (fun _ => h19) (fun _ => h20)
    (fun _ => h21)

private theorem coverBand2 (Goal : Int → Int → Prop)
    (h22 : Goal 5 (-44)) (h23 : Goal 5 (-42)) (h24 : Goal 5 38) (h25 : Goal 5 40)
    (h26 : Goal 5 42) (h27 : Goal 5 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 2 j :=
  coverEnum45 (coverCell Goal 2)
    (fun _ => h22) (fun _ => h23) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h24) (fun _ => h25) (fun _ => h26)
    (fun _ => h27)

private theorem coverBand3 (Goal : Int → Int → Prop)
    (h28 : Goal 7 (-44)) (h29 : Goal 7 (-40)) (h30 : Goal 7 (-38)) (h31 : Goal 7 (-30))
    (h32 : Goal 7 34) (h33 : Goal 7 36) (h34 : Goal 7 38) (h35 : Goal 7 40)
    (h36 : Goal 7 42) (h37 : Goal 7 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 3 j :=
  coverEnum45 (coverCell Goal 3)
    (fun _ => h28) (coverExcluded (by decide +kernel)) (fun _ => h29) (fun _ => h30)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h31)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h32)
    (fun _ => h33) (fun _ => h34) (fun _ => h35) (fun _ => h36)
    (fun _ => h37)

private theorem coverBand4 (Goal : Int → Int → Prop)
    (h38 : Goal 9 (-44)) (h39 : Goal 9 (-42)) (h40 : Goal 9 (-40)) (h41 : Goal 9 (-18))
    (h42 : Goal 9 (-4)) (h43 : Goal 9 2) (h44 : Goal 9 20) (h45 : Goal 9 34)
    (h46 : Goal 9 36) (h47 : Goal 9 38) (h48 : Goal 9 40) (h49 : Goal 9 42)
    (h50 : Goal 9 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 4 j :=
  coverEnum45 (coverCell Goal 4)
    (fun _ => h38) (fun _ => h39) (fun _ => h40) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h41) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h42) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h43)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h44) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h45)
    (fun _ => h46) (fun _ => h47) (fun _ => h48) (fun _ => h49)
    (fun _ => h50)

private theorem coverBand5 (Goal : Int → Int → Prop)
    (h51 : Goal 11 (-44)) (h52 : Goal 11 36) (h53 : Goal 11 38) (h54 : Goal 11 40)
    (h55 : Goal 11 42) (h56 : Goal 11 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 5 j :=
  coverEnum45 (coverCell Goal 5)
    (fun _ => h51) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h52) (fun _ => h53) (fun _ => h54) (fun _ => h55)
    (fun _ => h56)

private theorem coverBand6 (Goal : Int → Int → Prop)
    (h57 : Goal 13 (-44)) (h58 : Goal 13 (-34)) (h59 : Goal 13 (-28)) (h60 : Goal 13 (-18))
    (h61 : Goal 13 30) (h62 : Goal 13 34) (h63 : Goal 13 36) (h64 : Goal 13 38)
    (h65 : Goal 13 40) (h66 : Goal 13 42) (h67 : Goal 13 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 6 j :=
  coverEnum45 (coverCell Goal 6)
    (fun _ => h57) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h58) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h59) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h60) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h61) (coverExcluded (by decide +kernel)) (fun _ => h62)
    (fun _ => h63) (fun _ => h64) (fun _ => h65) (fun _ => h66)
    (fun _ => h67)

private theorem coverBand7 (Goal : Int → Int → Prop)
    (h68 : Goal 15 (-44)) (h69 : Goal 15 (-42)) (h70 : Goal 15 (-22)) (h71 : Goal 15 28)
    (h72 : Goal 15 32) (h73 : Goal 15 34) (h74 : Goal 15 36) (h75 : Goal 15 38)
    (h76 : Goal 15 40) (h77 : Goal 15 42) (h78 : Goal 15 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 7 j :=
  coverEnum45 (coverCell Goal 7)
    (fun _ => h68) (fun _ => h69) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h70)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h71) (coverExcluded (by decide +kernel)) (fun _ => h72) (fun _ => h73)
    (fun _ => h74) (fun _ => h75) (fun _ => h76) (fun _ => h77)
    (fun _ => h78)

private theorem coverBand8 (Goal : Int → Int → Prop)
    (h79 : Goal 17 (-44)) (h80 : Goal 17 (-40)) (h81 : Goal 17 (-36)) (h82 : Goal 17 (-34))
    (h83 : Goal 17 22) (h84 : Goal 17 34) (h85 : Goal 17 36) (h86 : Goal 17 38)
    (h87 : Goal 17 40) (h88 : Goal 17 42) (h89 : Goal 17 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 8 j :=
  coverEnum45 (coverCell Goal 8)
    (fun _ => h79) (coverExcluded (by decide +kernel)) (fun _ => h80) (coverExcluded (by decide +kernel))
    (fun _ => h81) (fun _ => h82) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h83) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h84)
    (fun _ => h85) (fun _ => h86) (fun _ => h87) (fun _ => h88)
    (fun _ => h89)

private theorem coverBand9 (Goal : Int → Int → Prop)
    (h90 : Goal 19 (-44)) (h91 : Goal 19 (-42)) (h92 : Goal 19 (-40)) (h93 : Goal 19 (-34))
    (h94 : Goal 19 (-18)) (h95 : Goal 19 (-10)) (h96 : Goal 19 6) (h97 : Goal 19 36)
    (h98 : Goal 19 38) (h99 : Goal 19 40) (h100 : Goal 19 42) (h101 : Goal 19 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 9 j :=
  coverEnum45 (coverCell Goal 9)
    (fun _ => h90) (fun _ => h91) (fun _ => h92) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h93) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h94) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h95) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h96) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h97) (fun _ => h98) (fun _ => h99) (fun _ => h100)
    (fun _ => h101)

private theorem coverBand10 (Goal : Int → Int → Prop)
    (h102 : Goal 21 (-44)) (h103 : Goal 21 (-42)) (h104 : Goal 21 (-32)) (h105 : Goal 21 16)
    (h106 : Goal 21 24) (h107 : Goal 21 38) (h108 : Goal 21 40) (h109 : Goal 21 42)
    (h110 : Goal 21 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 10 j :=
  coverEnum45 (coverCell Goal 10)
    (fun _ => h102) (fun _ => h103) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h104) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h105) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h106) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h107) (fun _ => h108) (fun _ => h109)
    (fun _ => h110)

private theorem coverBand11 (Goal : Int → Int → Prop)
    (h111 : Goal 23 (-44)) (h112 : Goal 23 (-42)) (h113 : Goal 23 (-38)) (h114 : Goal 23 (-34))
    (h115 : Goal 23 (-30)) (h116 : Goal 23 (-28)) (h117 : Goal 23 (-24)) (h118 : Goal 23 (-2))
    (h119 : Goal 23 22) (h120 : Goal 23 28) (h121 : Goal 23 30) (h122 : Goal 23 40)
    (h123 : Goal 23 42) (h124 : Goal 23 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 11 j :=
  coverEnum45 (coverCell Goal 11)
    (fun _ => h111) (fun _ => h112) (coverExcluded (by decide +kernel)) (fun _ => h113)
    (coverExcluded (by decide +kernel)) (fun _ => h114) (coverExcluded (by decide +kernel)) (fun _ => h115)
    (fun _ => h116) (coverExcluded (by decide +kernel)) (fun _ => h117) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h118) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h119) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h120) (fun _ => h121) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h122) (fun _ => h123)
    (fun _ => h124)

private theorem coverBand12 (Goal : Int → Int → Prop)
    (h125 : Goal 25 (-44)) (h126 : Goal 25 (-40)) (h127 : Goal 25 (-30)) (h128 : Goal 25 (-28))
    (h129 : Goal 25 (-14)) (h130 : Goal 25 (-12)) (h131 : Goal 25 (-2)) (h132 : Goal 25 2)
    (h133 : Goal 25 20) (h134 : Goal 25 42) (h135 : Goal 25 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 12 j :=
  coverEnum45 (coverCell Goal 12)
    (fun _ => h125) (coverExcluded (by decide +kernel)) (fun _ => h126) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h127)
    (fun _ => h128) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h129)
    (fun _ => h130) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h131) (coverExcluded (by decide +kernel)) (fun _ => h132)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h133) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h134)
    (fun _ => h135)

private theorem coverBand13 (Goal : Int → Int → Prop)
    (h136 : Goal 27 (-44)) (h137 : Goal 27 (-42)) (h138 : Goal 27 (-40)) (h139 : Goal 27 28)
    (h140 : Goal 27 30) (h141 : Goal 27 32) (h142 : Goal 27 44)
    : ∀ j : Nat, j < 45 → coverCell Goal 13 j :=
  coverEnum45 (coverCell Goal 13)
    (fun _ => h136) (fun _ => h137) (fun _ => h138) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h139) (fun _ => h140) (fun _ => h141) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h142)

private theorem coverBand14 (Goal : Int → Int → Prop)
    (h143 : Goal 29 (-44)) (h144 : Goal 29 (-32)) (h145 : Goal 29 (-26)) (h146 : Goal 29 (-24))
    (h147 : Goal 29 (-20)) (h148 : Goal 29 (-14)) (h149 : Goal 29 (-12)) (h150 : Goal 29 10)
    (h151 : Goal 29 18) (h152 : Goal 29 34)
    : ∀ j : Nat, j < 45 → coverCell Goal 14 j :=
  coverEnum45 (coverCell Goal 14)
    (fun _ => h143) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h144) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h145) (fun _ => h146) (coverExcluded (by decide +kernel))
    (fun _ => h147) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h148)
    (fun _ => h149) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h150)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h151)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h152)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand15 (Goal : Int → Int → Prop)
    (h153 : Goal 31 (-44)) (h154 : Goal 31 (-42)) (h155 : Goal 31 (-40)) (h156 : Goal 31 (-38))
    (h157 : Goal 31 (-32)) (h158 : Goal 31 (-30)) (h159 : Goal 31 (-28)) (h160 : Goal 31 (-26))
    (h161 : Goal 31 (-22)) (h162 : Goal 31 (-18))
    : ∀ j : Nat, j < 45 → coverCell Goal 15 j :=
  coverEnum45 (coverCell Goal 15)
    (fun _ => h153) (fun _ => h154) (fun _ => h155) (fun _ => h156)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h157) (fun _ => h158)
    (fun _ => h159) (fun _ => h160) (coverExcluded (by decide +kernel)) (fun _ => h161)
    (coverExcluded (by decide +kernel)) (fun _ => h162) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand16 (Goal : Int → Int → Prop)
    (h163 : Goal 33 (-44)) (h164 : Goal 33 (-42)) (h165 : Goal 33 (-40)) (h166 : Goal 33 (-36))
    (h167 : Goal 33 (-20)) (h168 : Goal 33 (-16)) (h169 : Goal 33 (-14)) (h170 : Goal 33 (-10))
    (h171 : Goal 33 2) (h172 : Goal 33 12) (h173 : Goal 33 14) (h174 : Goal 33 22)
    : ∀ j : Nat, j < 45 → coverCell Goal 16 j :=
  coverEnum45 (coverCell Goal 16)
    (fun _ => h163) (fun _ => h164) (fun _ => h165) (coverExcluded (by decide +kernel))
    (fun _ => h166) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h167) (coverExcluded (by decide +kernel)) (fun _ => h168) (fun _ => h169)
    (coverExcluded (by decide +kernel)) (fun _ => h170) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h171)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h172) (fun _ => h173) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h174) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand17 (Goal : Int → Int → Prop)
    (h175 : Goal 35 (-44)) (h176 : Goal 35 (-38)) (h177 : Goal 35 (-36)) (h178 : Goal 35 (-28))
    (h179 : Goal 35 2) (h180 : Goal 35 8) (h181 : Goal 35 18) (h182 : Goal 35 22)
    (h183 : Goal 35 34) (h184 : Goal 35 38)
    : ∀ j : Nat, j < 45 → coverCell Goal 17 j :=
  coverEnum45 (coverCell Goal 17)
    (fun _ => h175) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h176)
    (fun _ => h177) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h178) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h179)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h180) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h181)
    (coverExcluded (by decide +kernel)) (fun _ => h182) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h183)
    (coverExcluded (by decide +kernel)) (fun _ => h184) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand18 (Goal : Int → Int → Prop)
    (h185 : Goal 37 (-44)) (h186 : Goal 37 (-42)) (h187 : Goal 37 (-40)) (h188 : Goal 37 (-36))
    (h189 : Goal 37 (-28)) (h190 : Goal 37 (-6)) (h191 : Goal 37 (-4)) (h192 : Goal 37 4)
    (h193 : Goal 37 12) (h194 : Goal 37 18)
    : ∀ j : Nat, j < 45 → coverCell Goal 18 j :=
  coverEnum45 (coverCell Goal 18)
    (fun _ => h185) (fun _ => h186) (fun _ => h187) (coverExcluded (by decide +kernel))
    (fun _ => h188) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h189) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h190)
    (fun _ => h191) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h192) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h193) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h194)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand19 (Goal : Int → Int → Prop)
    (h195 : Goal 39 (-42)) (h196 : Goal 39 (-40)) (h197 : Goal 39 (-38)) (h198 : Goal 39 (-30))
    (h199 : Goal 39 0) (h200 : Goal 39 4) (h201 : Goal 39 16) (h202 : Goal 39 18)
    : ∀ j : Nat, j < 45 → coverCell Goal 19 j :=
  coverEnum45 (coverCell Goal 19)
    (coverExcluded (by decide +kernel)) (fun _ => h195) (fun _ => h196) (fun _ => h197)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h198)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h199) (coverExcluded (by decide +kernel))
    (fun _ => h200) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h201) (fun _ => h202)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand20 (Goal : Int → Int → Prop)
    (h203 : Goal 41 (-40)) (h204 : Goal 41 (-38)) (h205 : Goal 41 (-36)) (h206 : Goal 41 (-26))
    (h207 : Goal 41 (-18)) (h208 : Goal 41 2) (h209 : Goal 41 14) (h210 : Goal 41 16)
    (h211 : Goal 41 18)
    : ∀ j : Nat, j < 45 → coverCell Goal 20 j :=
  coverEnum45 (coverCell Goal 20)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h203) (fun _ => h204)
    (fun _ => h205) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h206) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h207) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h208)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h209) (fun _ => h210) (fun _ => h211)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand21 (Goal : Int → Int → Prop)
    (h212 : Goal 43 (-38)) (h213 : Goal 43 (-32)) (h214 : Goal 43 (-24)) (h215 : Goal 43 (-16))
    (h216 : Goal 43 (-6)) (h217 : Goal 43 (-2)) (h218 : Goal 43 0) (h219 : Goal 43 14)
    (h220 : Goal 43 18)
    : ∀ j : Nat, j < 45 → coverCell Goal 21 j :=
  coverEnum45 (coverCell Goal 21)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h212)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h213) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h214) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h215) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h216)
    (coverExcluded (by decide +kernel)) (fun _ => h217) (fun _ => h218) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h219) (coverExcluded (by decide +kernel)) (fun _ => h220)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand22 (Goal : Int → Int → Prop)
    (h221 : Goal 45 (-36)) (h222 : Goal 45 (-34)) (h223 : Goal 45 (-32)) (h224 : Goal 45 (-30))
    (h225 : Goal 45 (-24)) (h226 : Goal 45 (-18)) (h227 : Goal 45 2) (h228 : Goal 45 6)
    (h229 : Goal 45 8) (h230 : Goal 45 10) (h231 : Goal 45 18)
    : ∀ j : Nat, j < 45 → coverCell Goal 22 j :=
  coverEnum45 (coverCell Goal 22)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h221) (fun _ => h222) (fun _ => h223) (fun _ => h224)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h225) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h226) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h227)
    (coverExcluded (by decide +kernel)) (fun _ => h228) (fun _ => h229) (fun _ => h230)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (fun _ => h231)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

private theorem coverBand23 (Goal : Int → Int → Prop)
    (h232 : Goal 47 (-34)) (h233 : Goal 47 (-32)) (h234 : Goal 47 (-30)) (h235 : Goal 47 (-26))
    (h236 : Goal 47 (-24)) (h237 : Goal 47 (-22)) (h238 : Goal 47 (-20)) (h239 : Goal 47 (-16))
    (h240 : Goal 47 (-12)) (h241 : Goal 47 4) (h242 : Goal 47 8) (h243 : Goal 47 12)
    (h244 : Goal 47 20) (h245 : Goal 47 22)
    : ∀ j : Nat, j < 45 → coverCell Goal 23 j :=
  coverEnum45 (coverCell Goal 23)
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (fun _ => h232) (fun _ => h233) (fun _ => h234)
    (coverExcluded (by decide +kernel)) (fun _ => h235) (fun _ => h236) (fun _ => h237)
    (fun _ => h238) (coverExcluded (by decide +kernel)) (fun _ => h239) (coverExcluded (by decide +kernel))
    (fun _ => h240) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h241) (coverExcluded (by decide +kernel)) (fun _ => h242) (coverExcluded (by decide +kernel))
    (fun _ => h243) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (fun _ => h244) (fun _ => h245) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel)) (coverExcluded (by decide +kernel))
    (coverExcluded (by decide +kernel))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cover :
    let mask : Nat := 0x18a80af7000023a0093c000140d08890000e080221c00060a0004700024460045c505090002320023082d017000000015e78202200659060e00000000f80100a18185e19001002d5f8110000010fe000404404ff8200000035fe800000401fe8000008487e0000000003f8100902007fc000000046f8000000000fe020000001fec180000107
  ∀ x y : Int, 0 < x → x ≤ 47 → -44 ≤ y → y ≤ 44 →
    -81 ≤ x-y → x-y ≤ 81 → x.natAbs % 2 = 1 → y.natAbs % 2 = 0 → (x,y) ≠ ((1,4) : Int × Int) →
    mask.testBit (45 * (x.toNat / 2) + (y+44).toNat / 2) = true → Goal x y :=
  coverFromTable Goal (coverEnum24 (fun i => ∀ j : Nat, j < 45 → coverCell Goal i j)
    (coverBand0 Goal h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
    (coverBand1 Goal h12 h13 h14 h15 h16 h17 h18 h19 h20 h21)
    (coverBand2 Goal h22 h23 h24 h25 h26 h27)
    (coverBand3 Goal h28 h29 h30 h31 h32 h33 h34 h35 h36 h37)
    (coverBand4 Goal h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50)
    (coverBand5 Goal h51 h52 h53 h54 h55 h56)
    (coverBand6 Goal h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67)
    (coverBand7 Goal h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78)
    (coverBand8 Goal h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89)
    (coverBand9 Goal h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101)
    (coverBand10 Goal h102 h103 h104 h105 h106 h107 h108 h109 h110)
    (coverBand11 Goal h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124)
    (coverBand12 Goal h125 h126 h127 h128 h129 h130 h131 h132 h133 h134 h135)
    (coverBand13 Goal h136 h137 h138 h139 h140 h141 h142)
    (coverBand14 Goal h143 h144 h145 h146 h147 h148 h149 h150 h151 h152)
    (coverBand15 Goal h153 h154 h155 h156 h157 h158 h159 h160 h161 h162)
    (coverBand16 Goal h163 h164 h165 h166 h167 h168 h169 h170 h171 h172 h173 h174)
    (coverBand17 Goal h175 h176 h177 h178 h179 h180 h181 h182 h183 h184)
    (coverBand18 Goal h185 h186 h187 h188 h189 h190 h191 h192 h193 h194)
    (coverBand19 Goal h195 h196 h197 h198 h199 h200 h201 h202)
    (coverBand20 Goal h203 h204 h205 h206 h207 h208 h209 h210 h211)
    (coverBand21 Goal h212 h213 h214 h215 h216 h217 h218 h219 h220)
    (coverBand22 Goal h221 h222 h223 h224 h225 h226 h227 h228 h229 h230 h231)
    (coverBand23 Goal h232 h233 h234 h235 h236 h237 h238 h239 h240 h241 h242 h243 h244 h245))

end MovingAnt

namespace PackedAnt

open OMA.S_mo_404618

def shade (b : Finset Cell) : TwoFront.Color := fun p => decide (p ∈ b)

def headOf (a : Ant) : TwoFront.Head := ⟨a.position, a.direction⟩

def stateOf (s : Configuration) : TwoFront.State :=
  ⟨shade s.black, fun i => if i then headOf s.second else headOf s.first⟩

theorem shade_toggle (b : Finset Cell) (p : Cell) :
    shade (toggle b p) = TwoFront.flip (shade b) p := by
  funext q
  by_cases h : q = p
  · subst q
    by_cases hp : p ∈ b <;> simp [shade, toggle, TwoFront.flip, hp]
  · by_cases hp : p ∈ b <;> simp [shade, toggle, TwoFront.flip, hp, h]

theorem head_move (b : Finset Cell) (a : Ant) :
    headOf (moveAnt b a) = TwoFront.advance (shade b) (headOf a) := by
  rcases a with ⟨⟨x,y⟩, ⟨u,v⟩⟩
  by_cases h : (x,y) ∈ b <;> simp [headOf, moveAnt, TwoFront.advance, shade, h, TwoFront.add]

theorem state_step (s : Configuration) :
    stateOf (step s) = TwoFront.step (stateOf s) := by
  refine (TwoFront.same_state _ _).2 ⟨?_, ?_, ?_⟩
  · change shade (toggle (toggle s.black s.first.position) s.second.position) =
      TwoFront.flip (TwoFront.flip (shade s.black) s.first.position) s.second.position
    rw [shade_toggle, shade_toggle]
  · exact head_move s.black s.first
  · exact head_move s.black s.second

theorem run_initial (p q : Cell) (m : Nat) :
    TwoFront.run (TwoFront.initial p q) m = stateOf (step^[m] (initial p q)) := by
  induction m with
  | zero =>
    refine (TwoFront.same_state _ _).2 ⟨?_, rfl, rfl⟩
    change (fun _ : Cell => false) = shade ∅
    funext z
    simp [shade]
  | succ m ih => rw [TwoFront.run, ih, Function.iterate_succ_apply', state_step]

end PackedAnt

namespace MovingAnt

open OMA.S_mo_404618

theorem run_stateOf (s : Configuration) (i : Nat) :
    TwoFront.run (PackedAnt.stateOf s) i = PackedAnt.stateOf (step^[i] s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [TwoFront.run, ih, Function.iterate_succ_apply', PackedAnt.state_step]

theorem shifted_ant (s t : Ant) (d : Cell)
    (h : PackedAnt.headOf t = TwoFront.shift (PackedAnt.headOf s) d) :
    t = ⟨s.position + d, s.direction⟩ := by
  have hp : t.position = s.position + d := congrArg TwoFront.Head.pos h
  have hd : t.direction = s.direction := congrArg TwoFront.Head.dir h
  rw [← hp, ← hd]

-- The colour comparison at z gives forward inclusion. At z - d it also
-- detects any extra black cell on the translated front.
theorem agrees_of_board (s t : Configuration) (d c : Cell)
    (h : ∀ z, front d c z →
      (PackedAnt.stateOf t).board (TwoFront.add z d) = (PackedAnt.stateOf s).board z) :
    (∀ z ∈ s.black, front d c z → z + d ∈ t.black) ∧
    (∀ z ∈ t.black, front d c (z-d) → z - d ∈ s.black) := by
  constructor
  · intro z hz hf
    have e := h z hf
    change decide (z + d ∈ t.black) = decide (z ∈ s.black) at e
    exact of_decide_eq_true (e.trans (decide_eq_true hz))
  · intro z hz hf
    have e := h (z-d) hf
    change decide (z - d + d ∈ t.black) = decide (z - d ∈ s.black) at e
    rw [sub_add_cancel] at e
    exact of_decide_eq_true (e.symm.trans (decide_eq_true hz))

end MovingAnt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_404618_R2_H1_R2.H2 := by
  dsimp only [OMA.R_mo_404618_R2_H1_R2.H2]
  intro x y hx hx' hy hy' hb hb' ho he hn hm
  have oddX : x.natAbs % 2 = 1 := by
    obtain ⟨k,hk⟩ := ho
    omega
  have evenY : y.natAbs % 2 = 0 := by
    obtain ⟨k,hk⟩ := he
    omega
  obtain ⟨N,hN,a,b,p,q,h⟩ :=
    MovingAnt.cover x y hx hx' hy hy' hb hb' oddX evenY hn hm
  simp only [PackedAnt.run_initial, MovingAnt.run_stateOf] at h
  obtain ⟨geom,path,ha,hb2,boardA,boardB⟩ := h
  obtain ⟨p1,p2,q1,q2,a1,a2,b1,b2,sep⟩ := geom
  let s := OMA.S_mo_404618.step^[N] (OMA.S_mo_404618.initial (0,0) (x,y))
  let t := OMA.S_mo_404618.step^[104] s
  exact ⟨N,hN,a,b,p,q,p1,p2,q1,q2,a1,a2,b1,b2,sep,path,
    MovingAnt.shifted_ant s.first t.first a ha,
    MovingAnt.shifted_ant s.second t.second b hb2,
    MovingAnt.agrees_of_board s t a p boardA,
    MovingAnt.agrees_of_board s t b q boardB⟩
