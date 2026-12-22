import QuotientModel

def QuotientWitness.f222_t1 : QuotientWitness where
  t := 1
  seed := 20
  order := 7
  rowIndices := List.toArray [2, 4, 5, 3, 1, 8, 9]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6]
  inverseEntries := List.toArray [
    71, 71, 75, 1, 59, 21, 20,
    93, 70, 20, 8, 92, 94, 2,
    18, 65, 80, 6, 68, 65, 31,
    21, 90, 1, 0, 38, 86, 74,
    42, 68, 63, 65, 15, 82, 78,
    9, 48, 78, 34, 82, 13, 34,
    33, 95, 19, 71, 21, 95, 53
  ]

def QuotientWitness.f222_t2 : QuotientWitness where
  t := 2
  seed := 39
  order := 9
  rowIndices := List.toArray [2, 4, 5, 8, 1, 0, 6, 9, 10]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6, 7, 8]
  inverseEntries := List.toArray [
    27, 42, 18, 97, 62, 26, 98, 31, 12,
    5, 38, 2, 8, 60, 53, 40, 47, 0,
    18, 0, 97, 14, 38, 4, 70, 57, 0,
    79, 97, 89, 77, 32, 62, 56, 43, 47,
    51, 12, 58, 12, 12, 26, 22, 74, 58,
    63, 75, 41, 32, 14, 14, 93, 38, 78,
    75, 99, 72, 41, 16, 13, 39, 3, 4,
    29, 91, 22, 45, 79, 69, 18, 100, 78,
    76, 12, 76, 39, 35, 65, 38, 34, 8
  ]

def QuotientWitness.f222_t3 : QuotientWitness where
  t := 3
  seed := 58
  order := 9
  rowIndices := List.toArray [2, 4, 5, 3, 1, 6, 8, 9, 10]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6, 7, 8]
  inverseEntries := List.toArray [
    60, 87, 77, 46, 96, 35, 29, 28, 76,
    35, 72, 36, 6, 72, 65, 1, 92, 55,
    55, 4, 75, 95, 77, 58, 84, 34, 67,
    14, 5, 90, 86, 78, 41, 28, 74, 15,
    40, 4, 96, 19, 68, 68, 91, 20, 63,
    1, 81, 89, 96, 92, 28, 46, 100, 36,
    10, 36, 41, 17, 69, 18, 36, 92, 80,
    87, 96, 11, 15, 24, 60, 73, 27, 86,
    68, 2, 54, 96, 68, 45, 100, 32, 73
  ]

def QuotientWitness.f222_t4 : QuotientWitness where
  t := 4
  seed := 77
  order := 9
  rowIndices := List.toArray [0, 1, 2, 4, 5, 6, 8, 9, 10]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6, 7, 8]
  inverseEntries := List.toArray [
    23, 57, 31, 74, 67, 81, 73, 81, 70,
    37, 18, 75, 4, 42, 7, 7, 42, 96,
    5, 63, 35, 74, 50, 0, 3, 16, 14,
    89, 20, 84, 47, 21, 93, 96, 10, 80,
    72, 67, 0, 72, 23, 0, 3, 13, 26,
    78, 45, 70, 27, 34, 20, 28, 20, 31,
    41, 49, 61, 97, 98, 40, 94, 66, 45,
    24, 74, 10, 11, 100, 18, 53, 71, 43,
    24, 64, 62, 25, 49, 61, 18, 45, 7
  ]

def QuotientWitness.f222_t5 : QuotientWitness where
  t := 5
  seed := 96
  order := 9
  rowIndices := List.toArray [0, 1, 2, 4, 6, 5, 8, 9, 10]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6, 7, 8]
  inverseEntries := List.toArray [
    52, 90, 49, 95, 19, 54, 19, 16, 84,
    41, 14, 3, 28, 57, 35, 7, 37, 90,
    72, 4, 89, 39, 19, 41, 27, 90, 12,
    37, 50, 67, 13, 36, 44, 42, 20, 60,
    14, 36, 10, 65, 56, 41, 6, 96, 44,
    31, 96, 73, 14, 19, 37, 91, 5, 9,
    81, 19, 28, 61, 29, 47, 49, 82, 65,
    85, 100, 24, 42, 56, 73, 41, 50, 93,
    98, 1, 14, 53, 53, 49, 11, 44, 52
  ]

def QuotientWitness.f222_t6 : QuotientWitness where
  t := 6
  seed := 115
  order := 9
  rowIndices := List.toArray [0, 1, 2, 4, 5, 8, 6, 9, 10]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6, 7, 8]
  inverseEntries := List.toArray [
    19, 80, 32, 43, 59, 56, 39, 7, 94,
    19, 71, 9, 78, 46, 100, 49, 36, 82,
    31, 42, 36, 84, 37, 26, 3, 77, 84,
    9, 85, 73, 29, 99, 79, 75, 20, 51,
    15, 41, 40, 85, 0, 8, 76, 77, 28,
    86, 12, 14, 19, 22, 12, 10, 86, 74,
    87, 29, 64, 68, 68, 69, 10, 83, 94,
    99, 71, 28, 63, 2, 35, 51, 27, 30,
    26, 72, 28, 50, 86, 2, 6, 47, 34
  ]

def QuotientWitness.f222_t7 : QuotientWitness where
  t := 7
  seed := 134
  order := 7
  rowIndices := List.toArray [0, 1, 4, 5, 2, 8, 9]
  colIndices := List.toArray [0, 1, 2, 3, 4, 5, 6]
  inverseEntries := List.toArray [
    83, 94, 79, 68, 52, 79, 57,
    73, 20, 57, 43, 6, 70, 43,
    58, 73, 42, 79, 72, 68, 43,
    64, 66, 76, 57, 71, 97, 14,
    15, 24, 72, 27, 99, 72, 33,
    12, 96, 33, 1, 36, 38, 98,
    8, 41, 17, 72, 18, 27, 1
  ]

