import UFL.TableStream

namespace UFL.TableDecode
open UFL.TableStream UFL.WordStore UFL.BinaryWords UFL.DensePipeline

def rational (q : ℤ × ℕ) : ℚ := Rat.divInt q.1 q.2

def row (m : ℕ) (s : Tape) : Vector ℚ m × Tape :=
  let r := readFields m s
  (Vector.ofFn (fun i ↦ rational ((r.1[i.val]?).getD (0,1))),r.2)

def block (v : Vector ℚ m) := chunk (List.ofFn v.get)

theorem row_spec (v : Vector ℚ m) (s : Tape) :
    row m (block v++s)=(v,s) := by
  have h := read_chunk (List.ofFn v.get) s
  rw [List.length_ofFn] at h
  simp only [row,block,h]
  refine congrArg (fun fees : Vector ℚ m ↦ (fees,s)) ?_
  apply Vector.ext
  intro i hi
  simp [List.map_ofFn,Function.comp_def,hi,rational,Rat.num_divInt_den,Vector.get_eq_getElem]

def multiple (m : ℕ) : ℕ → Tape → List (Vector ℚ m) × Tape
  | 0,s => ([],s)
  | n+1,s =>
    let r := row m s
    let t := multiple m n r.2
    (r.1::t.1,t.2)

theorem multiple_spec (xs : List (Vector ℚ m)) (s : Tape) :
    multiple m xs.length ((xs.map block).flatten++s)=(xs,s) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,List.flatten_cons,List.append_assoc,multiple,row_spec,ih]

structure Decoded where
  m : ℕ
  n : ℕ
  fees : Vector ℚ m
  distances : Vector (Vector ℚ m) n

def data (t : Table m n) : Decoded := ⟨m,n,t.fees,t.distances⟩

def body (m n : ℕ) (s : Tape) : Decoded :=
  let f := row m s
  let r := multiple m n f.2
  ⟨m,n,f.1,Vector.ofFn (fun j ↦ (r.1[j.val]?).getD (Vector.replicate m 0))⟩

def decode (s : Tape) : Decoded :=
  let x := cut s
  let y := cut x.rest
  body (val x.field) (val y.field) y.rest

theorem header (m n : ℕ) (s : Tape) :
    decode (prepend (dim m) (prepend (dim n) s))=body m n s := by
  simp only [decode,cut_prepend,dim_correct]

theorem original (t : Table m n) : decode (tape t)=data t := by
  let xs := List.ofFn t.distances.get
  have e : rows t=xs.map block := by simp only [xs,List.map_ofFn,rows,block,Function.comp_def]
  have h : multiple m n (rows t).flatten=(xs,[]) := by
    rw [e]
    simpa only [xs,List.length_ofFn,List.append_nil] using multiple_spec xs []
  have first := row_spec t.fees (rows t).flatten
  change row m (chunk (List.ofFn t.fees.get)++(rows t).flatten)=_ at first
  simp only [tape,header,body,first,h,data]
  refine congrArg (fun ds : Vector (Vector ℚ m) n ↦ Decoded.mk m n t.fees ds) ?_
  apply Vector.ext
  intro i hi
  simp [xs,hi,Vector.get_eq_getElem]

#print axioms original
end UFL.TableDecode
