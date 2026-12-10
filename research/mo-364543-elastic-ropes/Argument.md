# Recovering a generic polygonal rope from its endpoint loads

This is a working mathematical proof of the dense-set assertion in Question′ of [MathOverflow 364543](https://mathoverflow.net/q/364543). The connected argument below has not been certified end to end by Lean. The checked components and the remaining interfaces are listed in the README.

Fix a number of original vertices and give their positions in Euclidean three-space the product topology. Competitors may have any finite number of vertices and may visit a position repeatedly. Consecutive vertices are distinct. At the endpoint of each segment put its unit tangent as a point load, and put the negative of that tangent at the starting point. Reversing one edge preserves its two loads. Sum coincident loads. For a generic original rope in the dense set described below, these loads determine its straight segments with multiplicity, allowing subdivisions.

## The literal question

A rope from 0 to 2e, for a unit vector e, has distinct vertices and satisfies the three-point and four-point conditions. Subdividing it at e gives a collinear triple and exactly the same loads. This example already appears in PR 163526. Its force-equivalent rope has no loop, so the example leaves Question′ open.

## A countable family of length minimization problems

Write x for the m marked positions. A pattern H consists of a number of free joints and a finite list of edges whose endpoints are marked or free joints. Repeated edges are allowed. Define M_H(x) as the infimum, over all free-joint positions, of the sum of the Euclidean edge lengths. Allow different joints to coincide in taking this infimum. Moving the marks x to x′, holding the free joints fixed, changes every edge length by at most twice the maximum displacement of a mark. The same estimate multiplied by the number of edges holds for the infimum. In particular M_H is continuous. Let L(x) be the original polygonal path length.

Define S_m to consist of general-position x outside the boundary of every closed set {x : M_H(x) = L(x)}. This describes S_m explicitly using integer incidence lists and Euclidean distances. Infima over free positions can equivalently be taken over rational coordinates by continuity. Each of these boundaries is nowhere dense. There are countably many H, and general position is open dense. For the latter fact, perturb vertices in turn off the finite union of previously determined points, lines and planes relevant to distinctness, collinearity and coplanarity. Baire's theorem gives density of S_m. The empty path and one-vertex case have zero length and no nonconstant equivalent competitor, by the length identity below.

Fix x in S_m and a force-equivalent competitor. For its pattern use one joint per distinct position, and attach every position shared with an original vertex to the corresponding mark. All marks are available, including any unused ones. Denote the full placement by X. For any vertex field v, summing force dotted with v gives the sum over edges ab of the unit tangent dotted with v(b)-v(a). Choosing v to be the identity gives total length. In particular the two lengths agree. The load at every free joint is zero. The inequality between a scalar projection and the norm now gives the minimizing property of X. For any placement Y of the same pattern with these marks fixed, its length is at least the sum of each old unit tangent dotted with the new edge vector. This sum is the old total length because only zero-load joints moved. Thus M_H(x)=L(x). Membership of x in S_m guarantees the same equality in an entire neighborhood U of x.

## Changing all directions of observation

Write A for a linear map near the identity. The transformed original has length L(Ax). Applying A to every joint of the given competitor produces an admissible placement for H at Ax. Hence
     
    L(Ax) = M_H(Ax) ≤ length(A X).

Take a unit axis u, and first consider all conjugates of a fixed near-identity linear distortion A by rotations. The inequality holds simultaneously for all these conjugates because U contains a ball about x. Averaging the length of a single transformed edge yields its old length times a scalar depending only on A. This follows from rotational invariance of normalized Haar measure and transitivity on the unit sphere. Summing and using equality of the old lengths gives equality of the averages on both sides. The continuous difference is nonnegative, and Haar measure gives positive mass to every open set, so the difference vanishes for every rotation. In particular the displayed inequality is equality for each near-identity A. For the one-axis stretches used below, the checked averaging lemma gives the same argument using ordinary Euclidean volume with a radial cutoff.

The transformed placement also has the same forces as the transformed original. To see this, vary all marked and free coordinates independently near AX. The competitor length continues to dominate the original length of its marks by the envelope equality on U; the difference attains zero at AX. Every edge there is nonzero because the chosen distortion is invertible. Its length is differentiable, and its coordinate gradients are exactly its endpoint forces. The vanishing derivative of the difference proves equality at the marks and zero total force at the free joints. Invertibility preserves distinct joint positions. This gives equality of the transformed atomic loads at each transformed position.

## Isolating strands parallel to one axis

At a position p, subtract the two signed lists of incident unit tangents, with the coefficient sign determined by incidence and by which rope supplied it. Write the result as pairs (a_i,v_i). For a fixed unit u take the linear distortion that multiplies the u-component by sqrt(1-t) and fixes its perpendicular plane. For t in a neighborhood of zero the preceding argument gives a vanishing transformed force difference. Project onto u and divide by sqrt(1-t). With b_i = a_i times the scalar product of v_i with u, and c_i = (v_i dot u)^2, this gives

    sum_i b_i (1 - t c_i)^(-1/2) = 0.

All c_i lie in [0,1]. Differentiating k times at zero and dividing by the nonzero common scalar gives sum_i b_i c_i^k = 0 for every nonnegative integer k. Passing to the limit leaves exactly sum_{i : c_i=1} b_i = 0. Equality c_i=1 characterizes tangents u and -u. Thus oriented endpoint charge agrees separately on every line through p. The argument applies also at a point occupied by only one of the ropes, using an empty incidence list on the other side.

## Recovering the path

Orient each occupied line by u, and use scalar coordinate in that direction. A segment with ordered coordinates l < r contributes charge -1 at l and +1 at r, for either order of traversal. Minus the sum of charges up to x is precisely the number of segments satisfying l ≤ x < r. The directional charge identity therefore gives equal strand counts everywhere on every occupied line. Taking closures of the half-open occupied intervals recovers the geometric support. Splitting at the finite collection of all vertices of both ropes on each segment gives identical elementary segments and identical traversal multiplicities.

For a general-position original the support is an embedded polygonal arc, covered once. It has no overlapping interiors and no intersection between nonconsecutive edges. The common refinement is a path graph. The refined competitor is a walk using each of its edges exactly once. Such a walk must start at a degree-one endpoint, and at every interior vertex the incoming edge leaves exactly one unused outgoing edge. It follows that it traverses the path in order or in reverse. Joining its consecutive collinear elementary pieces recovers the original competitor parametrization up to subdivision. In particular the competitor has no self-intersections. This proves the stated dense-set conclusion on paper. The argument uses the additional boundary-exclusion condition on x; it leaves the all-general-position strengthening in PR 163526 undecided.
