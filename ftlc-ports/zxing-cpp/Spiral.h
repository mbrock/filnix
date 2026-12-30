// BitMatrixCursor.h includes this inside namespace ZXing.
struct Spiral
{
    int radius;
    explicit Spiral(int r) : radius(r) {}

    struct Iterator
    {
        int r = 0;
        PointI p{0, 0};

        PointI operator*() const { return p; }
        bool operator!=(int limit) const { return r <= limit; }
        void operator++()
        {
            if (p.x == r && p.y == -r)
                ++r, ++p.x;
            else if (p.x == r && p.y < r)
                ++p.y;
            else if (p.y == r && p.x > -r)
                --p.x;
            else if (p.x == -r && p.y > -r)
                --p.y;
            else
                ++p.x;
        }
    };

    Iterator begin() const { return {}; }
    int end() const { return radius; }
};
